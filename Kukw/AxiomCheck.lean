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
  to with `formalizes`, links a declaration that is not a theorem, or a theorem
  that depends on `sorryAx`.

A requirement to be proved is linked to the theorems that prove it, such as the
theorems `M.initializer_p` and `M.act_p` that Veil's `#gen_theorems` adds for the
verification conditions of a property `p` of a model `M`. A property, an action
or any other definition is not a proof, whatever theorems mention it. The axioms
of a theorem include those of every declaration it depends on, so a `sorry` in
any part of a proof is found. A requirement that no spec links to yet is not
checked.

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
  /-- The linked declarations that are not theorems, such as properties and actions of a Veil model. -/
  notTheorems : Array Name := #[]
  /-- The linked theorems that depend on `sorryAx`. -/
  withSorry : Array Name := #[]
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
  /-- The requirements to be proved whose proofs are complete, with the theorems linked to them. -/
  proved : Array (Name × Array Name) := #[]
  /-- The requirements to be proved that link a declaration that is not a theorem, or whose proofs are not complete. -/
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
Checks the declarations of `env` for which `isChecked` holds, and the
requirements declared in `env`, as described in the module documentation.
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
  let links := traceLinks env
  let mut proved := #[]
  let mut unproved := #[]
  for (requirementId, level) in (requirementFormalLevels env).toArray.qsort (Name.lt ·.1 ·.1) do
    unless level == .proved do continue
    let linked := (links.filter (·.requirementId == requirementId)).map (·.decl)
    if linked.isEmpty then continue
    let linked := (NameSet.ofList linked.toList).toArray.qsort Name.lt
    let (theorems, notTheorems) := linked.partition fun decl => (env.find? decl).any (·.isTheorem)
    let withSorry := theorems.filter fun thm =>
      ((axioms.find? thm).getD (.ofList (axiomsOf env thm).toList)).contains ``sorryAx
    if notTheorems.isEmpty && withSorry.isEmpty then
      proved := proved.push (requirementId, theorems)
    else
      unproved := unproved.push { requirementId, notTheorems, withSorry }
  return { declCount := decls.size, disallowedAxioms, proved, unproved }

/-- The report of `result`, in lines of text. -/
def Result.report (result : Result) : String := Id.run do
  let names (ns : Array Name) : String := ", ".intercalate (ns.map (toString ∘ privateToUserName)).toList
  let mut lines := #[s!"Checked the axioms of {result.declCount} declarations."]
  for use in result.disallowedAxioms do
    lines := lines.push s!"error: {privateToUserName use.decl} depends on {names use.axioms}, which is not one of Lean's standard axioms"
  for req in result.unproved do
    for decl in req.notTheorems do
      lines := lines.push s!"error: {req.requirementId} is to be proved, but it links {privateToUserName decl}, which is not a theorem"
    for thm in req.withSorry do
      lines := lines.push s!"error: {req.requirementId} is to be proved, but its proof {privateToUserName thm} depends on sorryAx"
  for (requirementId, proof) in result.proved do
    lines := lines.push s!"{requirementId} is proved by {names proof}, which depend on no sorryAx."
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.AxiomCheck

end
