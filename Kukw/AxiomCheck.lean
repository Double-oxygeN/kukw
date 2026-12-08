module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic

/-!
# Checking the axioms of proofs

`Kukw.AxiomCheck.check` collects the axioms that the declarations of a project
depend on, and finds what the rules for proofs do not allow:

* A declaration depends on an axiom other than Lean's standard ones
  (`propext`, `Classical.choice` and `Quot.sound`) and `sorryAx`, such as
  `Lean.ofReduceBool` from `native_decide`, or an `axiom` of the project.
* A requirement whose decided formal level is "proved", and that a spec links
  to with `formalizes`, links a declaration that is neither a theorem nor a
  property, or has no complete proof.

A requirement to be proved links only what is proved: theorems, and properties,
which are declarations whose value is a proposition (see `isProperty`), such as
the properties of a Veil model. An action of a Veil model is not a property: it
has no proof of its own, and appears in proofs only through the properties it
preserves.

The proof of a linked theorem is the theorem itself. The proof of a linked
property is the set of theorems of the model it belongs to: a property `M.p`,
such as a property of a Veil model `M`, belongs to the model `M`, and the
theorems of the model are the theorems in the namespace `M`. They are checked
together, because the invariants of a model are proved together. A property has
a proof only if a theorem of its model is about it (see `isAbout`), such as the
theorems `M.act_p` that Veil's `#gen_theorems` adds for the verification
conditions of `M.p`. A proof that depends on `sorryAx` is not complete. A
requirement that no spec links to yet is not checked.

Below the formal level "proved", `sorryAx` is allowed, so that a spec can be
merged before its proofs are complete.
-/

public section

namespace Kukw.AxiomCheck

open Lean

/-- Lean's standard axioms, on which every declaration may depend. -/
def standardAxioms : NameSet :=
  .ofList [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether a declaration may depend on the axiom `ax`, apart from the rules for "proved". -/
def isAllowedAxiom (ax : Name) : Bool :=
  standardAxioms.contains ax || ax == ``sorryAx

/-- A declaration and some of the axioms it depends on. -/
structure AxiomUse where
  /-- The declaration. -/
  decl : Name
  /-- The axioms. -/
  axioms : Array Name
  deriving Repr, BEq, Inhabited

/-- A requirement to be proved, and the declarations that show it has no complete proof. -/
structure UnprovedRequirement where
  /-- The ID of the requirement. -/
  requirementId : Name
  /-- The linked declarations that are neither theorems nor properties, such as actions of a Veil model. -/
  notProvable : Array Name := #[]
  /-- The linked properties that no theorem of their model is about. -/
  withoutTheorems : Array Name
  /-- The theorems of its proof that depend on `sorryAx`. -/
  withSorry : Array Name
  deriving Repr, BEq, Inhabited

/-- What `check` found. -/
structure Result where
  /-- The number of declarations checked. -/
  declCount : Nat := 0
  /--
  The declarations that depend on axioms that are not allowed, with these axioms.
  A declaration is listed only where it brings in such an axiom itself, not
  through another declaration that is checked.
  -/
  disallowedAxioms : Array AxiomUse := #[]
  /-- The requirements to be proved whose proofs are complete, with the theorems of their proofs. -/
  proved : Array (Name × Array Name) := #[]
  /-- The requirements to be proved whose proofs are not complete. -/
  unproved : Array UnprovedRequirement := #[]
  deriving Repr, Inhabited

/-- Whether the check passed. -/
def Result.isOk (result : Result) : Bool :=
  result.disallowedAxioms.isEmpty && result.unproved.isEmpty

/-- `Lean.collectAxioms` runs in any monad with an environment; this one only reads it. -/
private abbrev EnvM := StateM Environment

private instance : MonadEnv EnvM where
  getEnv := get
  modifyEnv := modify

/-- The axioms that the declaration `decl` of `env` depends on. -/
def axiomsOf (env : Environment) (decl : Name) : Array Name :=
  (collectAxioms decl : EnvM (Array Name)).run' env

/-- Whether the declaration `decl` of `env` is in one of the modules `modules` or in a module below one of them. -/
def isInModules (env : Environment) (modules : List Name) (decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some idx =>
    let module := env.header.moduleNames[idx.toNat]!
    modules.any (·.isPrefixOf module)
  | none => false

/-- Whether the declaration `decl` of `env` is declared in the module that is being elaborated. -/
def isInCurrentModule (env : Environment) (decl : Name) : Bool :=
  (env.getModuleIdxFor? decl).isNone

/--
Whether `info` is a property: a declaration that is not a theorem and whose
value is a proposition, after its parameters, such as a property of a Veil model.
-/
def isProperty (info : ConstantInfo) : Bool :=
  !info.isTheorem && info.type.getForallBody.consumeMData.isProp

/--
Whether the statement of the theorem `thm` is about the declaration `decl`: it
uses `decl` or a declaration in the namespace of `decl`. A theorem in the
namespace of `decl`, such as the equation lemma `M.p.eq_1`, only describes
`decl` and is not about it.
-/
def isAbout (env : Environment) (decl thm : Name) : Bool :=
  let decl := privateToUserName decl
  !decl.isPrefixOf (privateToUserName thm) &&
    (env.find? thm).any fun info =>
      info.type.getUsedConstants.any fun used => decl.isPrefixOf (privateToUserName used)

/--
Checks the declarations of `env` for which `isChecked` holds, and the
requirements declared in `env`, as described in the module documentation.
Namespaces are compared by the names of the declarations as written, also for
private declarations.
-/
def check (env : Environment) (isChecked : Name → Bool) : Result := Id.run do
  let env := env.setExporting false
  let decls := env.constants.fold (init := #[]) fun decls name _ =>
    if isChecked name then decls.push name else decls
  let decls := decls.qsort Name.quickLt
  let axioms : NameMap NameSet := decls.foldl (init := {}) fun map decl =>
    map.insert decl (.ofList (axiomsOf env decl).toList)
  let axiomsOfChecked (decl : Name) : NameSet := (axioms.find? decl).getD ({} : NameSet)
  -- A declaration brings in an axiom itself when none of the checked
  -- declarations that it uses directly depends on the axiom.
  let mut disallowedAxioms := #[]
  for decl in decls do
    let disallowed := (axiomsOfChecked decl).toArray.filter (!isAllowedAxiom ·)
    if disallowed.isEmpty then continue
    let used := match env.find? decl with
      | some info => info.getUsedConstantsAsSet.toArray.filter (axioms.contains ·)
      | none => #[]
    let own := disallowed.filter fun ax => !used.any fun u => (axiomsOfChecked u).contains ax
    unless own.isEmpty do
      disallowedAxioms := disallowedAxioms.push { decl, axioms := own.qsort Name.quickLt }
  let theorems := decls.filter fun decl => (env.find? decl).any (·.isTheorem)
  let links := traceLinks env
  let mut proved := #[]
  let mut unproved := #[]
  for (requirementId, level) in (requirementFormalLevels env).toArray.qsort (Name.lt ·.1 ·.1) do
    unless level == .proved do continue
    let linked := (links.filter (·.requirementId == requirementId)).map (·.decl)
    if linked.isEmpty then continue
    let mut proof : NameSet := {}
    let mut notProvable := #[]
    let mut withoutTheorems := #[]
    for decl in linked do
      if (env.find? decl).any (·.isTheorem) then
        proof := proof.insert decl
        continue
      unless (env.find? decl).any isProperty do
        notProvable := notProvable.push decl
        continue
      let model := (privateToUserName decl).getPrefix
      let modelTheorems := if model.isAnonymous then #[] else
        theorems.filter fun thm => model.isPrefixOf (privateToUserName thm)
      unless modelTheorems.any (isAbout env decl) do
        withoutTheorems := withoutTheorems.push decl
      proof := modelTheorems.foldl NameSet.insert proof
    let proofTheorems := proof.toArray.qsort Name.lt
    let withSorry := proofTheorems.filter fun thm =>
      ((axioms.find? thm).getD (.ofList (axiomsOf env thm).toList)).contains ``sorryAx
    if notProvable.isEmpty && withoutTheorems.isEmpty && withSorry.isEmpty then
      proved := proved.push (requirementId, proofTheorems)
    else
      unproved := unproved.push { requirementId, notProvable, withoutTheorems, withSorry }
  return { declCount := decls.size, disallowedAxioms, proved, unproved }

/-- The report of `result`, in lines of text. -/
def Result.report (result : Result) : String := Id.run do
  let names (ns : Array Name) : String := ", ".intercalate (ns.map (toString ∘ privateToUserName)).toList
  let mut lines := #[s!"Checked the axioms of {result.declCount} declarations."]
  for use in result.disallowedAxioms do
    lines := lines.push s!"error: {privateToUserName use.decl} depends on {names use.axioms}, which is not one of Lean's standard axioms"
  for req in result.unproved do
    for decl in req.notProvable do
      lines := lines.push s!"error: {req.requirementId} is to be proved, but it links {privateToUserName decl}, which is neither a theorem nor a property"
    for decl in req.withoutTheorems do
      lines := lines.push s!"error: {req.requirementId} is to be proved, but no theorem of the model of its property {privateToUserName decl} is about it"
    for thm in req.withSorry do
      lines := lines.push s!"error: {req.requirementId} is to be proved, but its proof {privateToUserName thm} depends on sorryAx"
  for (requirementId, proof) in result.proved do
    lines := lines.push s!"{requirementId} is proved: none of the {proof.size} theorems of its proof depends on sorryAx."
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.AxiomCheck

end
