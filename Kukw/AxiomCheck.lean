module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic

/-!
# Checking the axioms of proofs

`Kukw.AxiomCheck.check` collects the axioms that the declarations of the formal
base of a project depend on, and finds what the rules for proofs do not allow:

* A declaration depends on an axiom other than Lean's standard ones
  (`propext`, `Classical.choice` and `Quot.sound`) and `sorryAx`, such as an
  axiom that `native_decide` adds, or an `axiom` of the project.
* An acceptance criterion whose decided verification level is `proved`, and
  that a spec links to with `formalizes`, has no complete proof.

The proof of a criterion to be proved is found from the declarations linked to
it:

* A temporal property of a Veil model, linked inside the model with its formula,
  is proved by the theorem of `prove_temporal_by`, by the theorem of
  `prove_progress_by`, that every state of the model has a next one, and by every
  theorem of the verification conditions of the model, all of which `formalizes`
  recorded (see `Kukw.TraceLink`). The verification conditions prove the
  invariants of the model, which the theorem of the property assumes. Each of
  the theorems must exist, so `#gen_theorems` runs before the link.
* A theorem, linked with the proposition that it proves, is its own proof.
* Any other declaration of a Veil model, such as an action or a `safety`
  property, is not part of the proof. `kukw check-links` reports such a link (see `Kukw.LinkCheck`).

The axioms of a theorem include those of every declaration it depends on, so a
`sorry` in any part of a proof is found. A criterion that no spec links to yet
is not checked. Below the level `proved`, `sorryAx` is allowed, so that a spec
can be merged before its proofs are complete.
-/

public section

namespace Kukw.AxiomCheck

open Lean

-- kukw: implements CHECK_001.allowed_axioms; follows DeclarationAxioms.allowed_iff
/-- Lean's standard axioms, on which every declaration may depend. -/
def standardAxioms : NameSet :=
  .ofList [``propext, ``Classical.choice, ``Quot.sound]

-- kukw: implements CHECK_001.allowed_axioms; follows DeclarationAxioms.allowed_iff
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

/-- What a declaration linked to a criterion to be proved is, as the check sees it. -/
inductive LinkedDecl where
  /-- A theorem, and whether it depends on `sorryAx`. -/
  | theorem (usesSorry : Bool)
  -- kukw: implements linked_temporal_property; follows RequirementProofs.Linked.temporal
  /--
  A temporal property of a Veil model, with the theorem that proves it and the
  theorem that every state of the model has a next one, and with the theorems of
  the verification conditions of the model: for each, whether it depends on
  `sorryAx`, or `none` when it does not exist as a theorem.
  -/
  | temporal (theorems conditions : Array (Name × Option Bool))
  /-- Any other declaration, which is not part of the proof. -/
  | other
  deriving Repr, BEq, Inhabited

-- kukw: implements TRACE_002.missing_proof, TRACE_002.sorry_found; follows RequirementProofs.passes_proved
/-- Whether a linked declaration is part of the proof of its criterion: a theorem or a temporal property. -/
def LinkedDecl.isProof : LinkedDecl → Bool
  | .other => false
  | _ => true

-- kukw: implements TRACE_002.missing_proof, TRACE_002.sorry_found; follows RequirementProofs.not_complete_of_missing, RequirementProofs.not_complete_of_proved_nil, RequirementProofs.not_complete_theorem_sorry, RequirementProofs.not_complete_of_sorry
/-- Whether a linked declaration is a complete proof: it is a theorem, or a temporal property whose model has at least one verification condition, and every theorem of its proof exists and none depends on `sorryAx`. -/
def LinkedDecl.isCompleteProof : LinkedDecl → Bool
  | .theorem usesSorry => !usesSorry
  | .temporal theorems conditions => !conditions.isEmpty && (theorems ++ conditions).all (·.2 == some false)
  | .other => false

-- kukw: implements TRACE_002.missing_proof, TRACE_002.sorry_found, TRACE_002.below_proved; follows RequirementProofs.passes_proved, RequirementProofs.passes_of_ne_proved
/-- Whether a criterion at the level `level`, linked to the declarations `links`, passes the check of its proofs. -/
def proofsPass (level : VerificationLevel) (links : List LinkedDecl) : Bool :=
  level != .proved || links.all fun d => !d.isProof || d.isCompleteProof

/-- A criterion to be proved, and the declarations that show it has no complete proof. -/
structure UnprovedCriterion where
  /-- The full name of the criterion, such as `CORE_001.prints_version`. -/
  criterion : Name
  /-- The linked temporal properties whose model has no verification conditions. -/
  withoutConditions : Array Name := #[]
  /-- The theorems of the proofs of the linked properties that do not exist, because `#gen_theorems` did not run before the link. -/
  missingTheorems : Array Name := #[]
  /-- The linked theorems, and the theorems of the proofs of linked properties, that depend on `sorryAx`. -/
  withSorry : Array Name := #[]
  deriving Repr, BEq, Inhabited

/-- What a proof of a criterion consists of: a linked property with the number of theorems of its proof, or a linked theorem. -/
inductive ProofPart where
  /-- A property of a Veil model, proved by this number of theorems. -/
  | property (name : Name) (theorems : Nat)
  /-- A theorem. -/
  | theorem (name : Name)
  deriving Repr, BEq, Inhabited

/-- What `check` found. -/
structure Result where
  /-- The number of declarations checked. -/
  declCount : Nat := 0
  /--
  The declarations that depend on axioms that are not allowed, with these axioms.
  A declaration is listed only where it brings in such an axiom itself, not
  through another declaration that is checked. The declarations, and the axioms
  of each, are in the order of `userNameLt`.
  -/
  disallowedAxioms : Array AxiomUse := #[]
  /-- The criteria to be proved whose proofs are complete, by their full names, with the parts of their proofs. -/
  proved : Array (Name × Array ProofPart) := #[]
  /-- The criteria to be proved whose proofs are not complete. -/
  unproved : Array UnprovedCriterion := #[]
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

-- kukw: implements CHECK_001.checked_declarations; follows DeclarationAxioms.isChecked_iff
/-- Whether the module `module` belongs to the formal base: it is `Requirements` or `Specs`, or its name starts with one of them. -/
def isFormalBaseModule (module : Name) : Bool :=
  (`Requirements).isPrefixOf module || (`Specs).isPrefixOf module

-- kukw: implements CHECK_001.checked_declarations; follows DeclarationAxioms.mem_checked
/-- Whether the declaration `decl` of `env` is declared in a module of the formal base. -/
def isInFormalBase (env : Environment) (decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some idx => isFormalBaseModule env.header.moduleNames[idx.toNat]!
  | none => false

/-- Whether the declaration `decl` of `env` is declared in the module that is being elaborated. -/
def isInCurrentModule (env : Environment) (decl : Name) : Bool :=
  (env.getModuleIdxFor? decl).isNone

/--
Whether the name `a` comes before `b` as the report shows them: those of
private names without their module, compared component by component, and a name
before the names that it is a prefix of.
-/
def userNameLt (a b : Name) : Bool :=
  let parts (n : Name) : List String := (privateToUserName n).components.map fun
    | .str _ s => s
    | c => c.toString
  decide (parts a < parts b)

/-- The names `names` in the order of `userNameLt`. -/
def sortByUserName (names : Array Name) : Array Name :=
  names.qsort userNameLt

/--
The declaration for which a tactic such as `native_decide` added the axiom
`ax`, and the tactic: `nat` and `native_decide` for
`nat._native.native_decide.ax_1_1`. `none` when `ax` is not named as Lean names
these axioms.
-/
def nativeAxiomOrigin? (ax : Name) : Option (Name × Name) :=
  match ax with
  | .str tacticPart last =>
    if !last.startsWith "ax_" then none else
    -- The tactic is the part between the component `_native` and the last one.
    let rec go (n : Name) (tactic : List String) : Option (Name × Name) :=
      match n with
      | .str pre "_native" =>
        if tactic.isEmpty || pre.isAnonymous then none
        else some (pre, tactic.foldl (· ++ Name.mkSimple ·) .anonymous)
      | .str pre s => go pre (s :: tactic)
      | _ => none
    go tacticPart []
  | _ => none

/-- How the report names the tactic `tactic` of `nativeAxiomOrigin?`: `decide +native` for `decide`, which adds an axiom only with `+native`. -/
def nativeTacticText (tactic : Name) : String :=
  if tactic == `decide then "decide +native" else tactic.toString

-- kukw: implements CHECK_001.allowed_axioms, CHECK_001.own_axioms, TRACE_002.missing_proof, TRACE_002.sorry_found; follows DeclarationAxioms.mem_reported, DeclarationAxioms.mem_ownAxioms
/--
Checks the declarations of `env` for which `isChecked` holds, and the
acceptance criteria declared in `env`, as described in the module
documentation.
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
      disallowedAxioms := disallowedAxioms.push ({ decl, axioms := sortByUserName own } : AxiomUse)
  disallowedAxioms := disallowedAxioms.qsort (userNameLt ·.decl ·.decl)
  let links := traceLinks env
  let usesSorry (thm : Name) : Bool :=
    ((axioms.find? thm).getD (.ofList (axiomsOf env thm).toList)).contains ``sorryAx
  let isTheorem (decl : Name) : Bool := (env.find? decl).any (·.isTheorem)
  let classify (link : TraceLink) : LinkedDecl :=
    if isTheorem link.decl then .theorem (usesSorry link.decl)
    else match link.temporalProof with
      | some proof =>
        let statuses := Array.map fun thm => (thm, if isTheorem thm then some (usesSorry thm) else none)
        .temporal (statuses proof) (statuses (link.modelProof.getD #[]))
      | none => .other
  let mut proved := #[]
  let mut unproved := #[]
  for c in Kukw.criteria env do
    unless c.level == .proved do continue
    let criterion := c.fullName
    let linked := links.filter (·.criterion == criterion)
    if linked.isEmpty then continue
    -- Every link is checked, also when a declaration is linked more than once.
    let decls := linked.map classify
    let mut entry : UnprovedCriterion := { criterion }
    -- The parts of the proof, each declaration once, in the order of its name.
    let mut parts : NameMap ProofPart := {}
    for (link, decl) in linked.zip decls do
      match decl with
      | .theorem usesSorry =>
        if usesSorry then entry := { entry with withSorry := entry.withSorry.push link.decl }
        parts := parts.insert link.decl (.theorem link.decl)
      | .temporal theorems conditions =>
        let proof := theorems ++ conditions
        if conditions.isEmpty then entry := { entry with withoutConditions := entry.withoutConditions.push link.decl }
        for (thm, status) in proof do
          match status with
          | none => entry := { entry with missingTheorems := entry.missingTheorems.push thm }
          | some true => entry := { entry with withSorry := entry.withSorry.push thm }
          | some false => pure ()
        parts := parts.insert link.decl (.property link.decl proof.size)
      | .other => pure ()
    if proofsPass c.level decls.toList then
      unless parts.isEmpty do
        proved := proved.push (criterion, (parts.toArray.qsort (userNameLt ·.1 ·.1)).map (·.2))
    else
      let sorted (names : Array Name) := sortByUserName (NameSet.ofList names.toList).toArray
      unproved := unproved.push {
        criterion
        withoutConditions := sorted entry.withoutConditions
        missingTheorems := sorted entry.missingTheorems
        withSorry := sorted entry.withSorry }
  return { declCount := decls.size, disallowedAxioms, proved, unproved }

-- kukw: implements CHECK_001.report, TRACE_002.report
/-- The report of `result`, in lines of text. -/
def Result.report (result : Result) : String := Id.run do
  let names (ns : Array Name) : String := ", ".intercalate (ns.map (toString ∘ privateToUserName)).toList
  let mut lines := #[s!"Checked the axioms of {result.declCount} declarations."]
  -- The axioms that a tactic such as `native_decide` added for a declaration
  -- are reported in one line about that declaration, with the axioms that they
  -- bring in, and every other reported declaration in a line of its own. The
  -- lines are in the order of the names that they start with.
  let theAxioms (axs : Array Name) (text : Name → String) : String :=
    (if axs.size == 1 then "the axiom " else "the axioms ") ++ ", ".intercalate (axs.map text).toList
  let axiomText (ax : Name) : String :=
    let ax := privateToUserName ax
    match nativeAxiomOrigin? ax with
    | some (decl, tactic) => s!"{ax} (from {nativeTacticText tactic} in {decl})"
    | none => toString ax
  let mut axiomLines : Array (Name × String) := #[]
  -- For each declaration and tactic: the axioms that the tactic added, and the
  -- other axioms that these bring in.
  let mut added : Array (Name × Name × Array Name × Array Name) := #[]
  for use in result.disallowedAxioms do
    let decl := privateToUserName use.decl
    let others := use.axioms.filter (· != use.decl)
    let dependsOn := theAxioms others axiomText
    if use.axioms.contains use.decl then
      if let some (origin, tactic) := nativeAxiomOrigin? decl then
        added := match added.findIdx? (fun (o, t, _) => o == origin && t == tactic) with
          | some i => added.modify i fun (o, t, axs, brought) => (o, t, axs.push decl, brought ++ others)
          | none => added.push (origin, tactic, #[decl], others)
      else if others.isEmpty then
        axiomLines := axiomLines.push (decl, s!"{decl} is an axiom")
      else
        axiomLines := axiomLines.push (decl, s!"{decl} is an axiom and depends on {dependsOn}")
    else
      axiomLines := axiomLines.push (decl, s!"{decl} depends on {dependsOn}")
  for (origin, tactic, axs, brought) in added do
    let brought := sortByUserName (NameSet.ofList brought.toList).toArray
    let bringsIn := if brought.isEmpty then "" else s!" and brings in {theAxioms brought axiomText}"
    axiomLines := axiomLines.push
      (origin, s!"{origin} uses {nativeTacticText tactic}, which adds {theAxioms axs toString}{bringsIn}")
  for (_, line) in axiomLines.qsort fun a b => userNameLt a.1 b.1 || (a.1 == b.1 && a.2 < b.2) do
    lines := lines.push s!"error: {line}; only Lean's standard axioms and sorryAx are allowed"
  for entry in result.unproved do
    for decl in entry.withoutConditions do
      lines := lines.push s!"error: {entry.criterion} is to be proved, but the model of property {privateToUserName decl} has no verification conditions: link the property after `#gen_spec` and `#gen_theorems`"
    unless entry.missingTheorems.isEmpty do
      lines := lines.push s!"error: {entry.criterion} is to be proved, but the theorems {names entry.missingTheorems} of the proofs of its properties do not exist: prove them, and run `#gen_theorems`, before the links"
    for thm in entry.withSorry do
      lines := lines.push s!"error: {entry.criterion} is to be proved, but its proof {privateToUserName thm} depends on sorryAx"
  for (criterion, parts) in result.proved do
    let partText : ProofPart → String
      | .property name n => s!"property {privateToUserName name} ({n} theorems)"
      | .theorem name => s!"theorem {privateToUserName name}"
    lines := lines.push s!"{criterion} is proved by {", ".intercalate (parts.map partText).toList}, without sorryAx."
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.AxiomCheck

end
