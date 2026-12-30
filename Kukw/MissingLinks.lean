module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck
public import Kukw.FollowedDeclarations

/-!
# Finding the links that are missing or repeated

`Kukw.MissingLinks.check` finds, from the formal base of a project and the
`kukw:` comments of its implementation:

* the acceptance criteria at `modelChecked` or `proved` that a proposition formalizes,
  and of whose predicates, functions and actions no comment names one after `follows`;
* the declarations that a spec links to a term and that no comment names after
  `follows`;
* the terms that no acceptance criterion refers to, directly or through the
  definitions of other terms;
* the terms to which the specs link more than once, which `formalizes` rejects
  only where it sees the other link;
* the terms without a declaration that a criterion at `modelChecked` or `proved` refers
  to in its own text;
* the terms that such a criterion refers to and whose declaration none of the
  propositions that formalize it uses.

`kukw check-links` reports them, and `kukw show-requirements` shows them for the
requirements that it shows. A comment of a wrong form names nothing.
-/

public section

namespace Kukw.MissingLinks

open Lean
open Kukw.TraceCommentCheck (Comment)

/-! ## The terms that criteria refer to -/

-- kukw: follows Glossary.reachedTerms
/--
The terms among `glossary`, in their order, that `names` refer to, directly or
through the definitions of other terms, each once. In `glossary`, each term
comes after the terms that its definition refers to, so one pass from the last
term to the first finds them all.
-/
def reachedTerms (glossary : Array GlossaryTerm) (names : List Name) : Array GlossaryTerm :=
  let (_, reached) := glossary.foldr (init := (names, [])) fun t (needed, reached) =>
    if needed.contains t.name then (needed ++ t.definition.terms, t :: reached) else (needed, reached)
  reached.toArray

-- kukw: end
/-- The reference names of the terms that the slots of the criteria `criteria` refer to. -/
def referencesOf (criteria : Array Criterion) : List Name :=
  criteria.toList.flatMap (·.pattern.slots.flatMap (·.terms))

-- kukw: follows MissingLinks.unreferencedTerms
/-- The terms among `glossary` that no criterion among `criteria` refers to, directly or through the definitions of other terms. -/
def unreferencedTerms (glossary : Array GlossaryTerm) (criteria : Array Criterion) : Array GlossaryTerm :=
  let reached := reachedTerms glossary (referencesOf criteria)
  glossary.filter fun t => !reached.any (·.name == t.name)

/-! ## What no implementation follows -/

-- kukw: follows MissingLinks.followedBy
/-- What the well-formed `follows` comments among `comments` name. -/
def followed (comments : Array Comment) : NameSet :=
  comments.foldl (init := {}) fun set c =>
    match c.read with
    | .ok { kind := .follows, declarations, .. } => declarations.foldl NameSet.insert set
    | _ => set

-- kukw: follows MissingLinks.unfollowedDeclarations
/-- The links among `links` of a term to a declaration that no well-formed `follows` comment among `comments` names. -/
def unfollowedDeclarations (links : Array TermLink) (comments : Array Comment) : Array TermLink :=
  let named := followed comments
  links.filter fun l => !named.contains (privateToUserName l.decl)

/-! ## The declarations of terms -/

-- kukw: follows MissingLinks.severalDeclarations
/-- The terms among `terms` to which more than one of `links` links, each with the declarations that are linked to it. -/
def severalDeclarations (terms : Array GlossaryTerm) (links : Array TermLink) : Array (GlossaryTerm × Array Name) :=
  terms.filterMap fun t =>
    let decls := (links.filter (·.term == t.name)).map (·.decl)
    if decls.size > 1 then some (t, decls) else none

-- kukw: follows MissingLinks.unrepresentedTerms
/--
The terms among `terms` to which none of `links` links a declaration and to which a
criterion among `criteria` at `modelChecked` or `proved` refers in its own text,
each with these criteria.
-/
def unrepresentedTerms (terms : Array GlossaryTerm) (links : Array TermLink) (criteria : Array Criterion) :
    Array (GlossaryTerm × Array Criterion) :=
  let formal := criteria.filter (·.level matches .modelChecked | .proved)
  terms.filterMap fun t =>
    let needing := formal.filter fun c => (referencesOf #[c]).contains t.name
    if needing.isEmpty || links.any (·.term == t.name) then none else some (t, needing)

-- kukw: follows MissingLinks.claimsOf
/--
The links among `links` whose claims formalize the criterion `c`: at `proved`, those
that state what they prove after `as`, and at `modelChecked`, those of the
properties of a Veil model that are linked inside their model.
-/
def claimsOf (links : Array TraceLink) (c : Criterion) : Array TraceLink :=
  links.filter fun l => l.criterion == c.fullName &&
    match c.level, l.linked with
    | .proved, .theorem | .proved, .modelTheorem | .proved, .temporal .. => true
    | .modelChecked, .property _ => true
    | _, _ => false

-- kukw: follows MissingLinks.uses
/--
Whether the claim of the link `link` uses the declaration `decl`: it names it, also as a field
or a constructor that only its text writes, or a declaration in whose own type, as
`signature` gives the names in it, `decl` occurs.
-/
def uses (signature : Name → Array Name) (link : TraceLink) (decl : Name) : Bool :=
  link.names.any fun name => name == decl || (signature name).contains decl

-- kukw: follows MissingLinks.unusedDeclarations
/--
The terms among `terms` to which one of `termLinks` links a declaration, each with the
criteria among `criteria` that refer to the term in their own text and of whose
claims among `links` none uses a declaration of the term. A criterion without a claim is
not among them, and neither is one below `modelChecked`.
-/
def unusedDeclarations (signature : Name → Array Name) (terms : Array GlossaryTerm) (termLinks : Array TermLink)
    (criteria : Array Criterion) (links : Array TraceLink) : Array (GlossaryTerm × Array Criterion) :=
  let claimed := criteria.filterMap fun c =>
    let claims := claimsOf links c
    if claims.isEmpty then none else some (c, referencesOf #[c], claims)
  terms.filterMap fun t =>
    let decls := (termLinks.filter (·.term == t.name)).map (·.decl)
    let unusing := claimed.filter fun (_, references, claims) =>
      references.contains t.name && !claims.any fun l => decls.any (uses signature l)
    if decls.isEmpty || unusing.isEmpty then none else some (t, unusing.map (·.1))

-- kukw: end
/--
The names in the type of each declaration of `env`. The environment is read with
the declarations that their modules do not export. An action of a Veil model has none,
because Veil puts into its type what its guards need, which the action contains and
does not take as an argument.
-/
def signatures (env : Environment) : Name → Array Name :=
  let env := env.setExporting false
  fun name => if isVeilAction env name then #[] else (env.find? name).elim #[] (·.type.getUsedConstants)

/-! ## The criteria that are not implemented -/

-- kukw: follows MissingLinks.missingImplementations
/--
The criteria among `criteria` that a claim formalizes, and for which no well-formed
`follows` comment among `comments` names a declaration that shows that they are
implemented. `followable` is what the links of the specs let code follow. A criterion without a claim is not among them, and
neither is one below `modelChecked`.
-/
def missingImplementations (followable : Array FollowedDeclarations.Followable) (criteria : Array Criterion)
    (comments : Array Comment) : Array Criterion :=
  let named := followed comments
  let links := followable.map (·.link)
  criteria.filter fun c => !(claimsOf links c).isEmpty &&
    !followable.any fun f => f.link.criterion == c.fullName && f.shows.any named.contains

-- kukw: end
/-! ## The check -/

/-- What `check` found. -/
structure Result where
  /-- The number of criteria at `modelChecked` or `proved`, whose implementation it checked. -/
  criterionCount : Nat := 0
  /-- The number of terms with a declaration, whose implementation it checked. -/
  termCount : Nat := 0
  /-- The formalized criteria of whose predicates, functions and actions no implementation follows one. -/
  criteria : Array Criterion := #[]
  /-- The links to terms whose declaration no implementation follows. -/
  unfollowed : Array TermLink := #[]
  /-- The terms that no criterion refers to. -/
  unreferenced : Array GlossaryTerm := #[]
  /-- The terms to which the specs link more than once, with the declarations that are linked to them. -/
  repeated : Array (GlossaryTerm × Array Name) := #[]
  /-- The terms without a declaration that criteria at `modelChecked` or `proved` refer to, with these criteria. -/
  unrepresented : Array (GlossaryTerm × Array Criterion) := #[]
  /-- The terms whose declaration no claim of a criterion that refers to them uses, with these criteria. -/
  unused : Array (GlossaryTerm × Array Criterion) := #[]
  deriving Repr, Inhabited

/-- Whether the check passed. -/
def Result.isOk (result : Result) : Bool :=
  result.criteria.isEmpty && result.unfollowed.isEmpty && result.unreferenced.isEmpty &&
    result.repeated.isEmpty && result.unrepresented.isEmpty && result.unused.isEmpty

/-- Finds the links that the comments `comments` leave out, for the criteria, the terms and the links of the specs of `env`, the terms that no criterion refers to, those with several declarations or without one that they need, and those whose declaration is not used. -/
def check (env : Environment) (comments : Array Comment) : Result :=
  let criteria := Kukw.criteria env
  let glossary := glossaryTerms env
  let links := termLinks env
  { criterionCount := (criteria.filter (·.level matches .modelChecked | .proved)).size
    termCount := (glossary.filter fun t => links.any (·.term == t.name)).size
    criteria := missingImplementations (FollowedDeclarations.ofLinks env (traceLinks env)) criteria comments
    unfollowed := unfollowedDeclarations links comments
    unreferenced := unreferencedTerms glossary criteria
    repeated := severalDeclarations glossary links
    unrepresented := unrepresentedTerms glossary links criteria
    unused := unusedDeclarations (signatures env) glossary links criteria (traceLinks env) }

/-- `names`, separated by commas. -/
private def commaSeparated (names : Array Name) : String :=
  ", ".intercalate (names.map toString).toList

/-- `n` followed by `singular` when `n` is 1 and by `plural` otherwise. -/
private def count (n : Nat) (singular plural : String) : String :=
  s!"{n} {if n == 1 then singular else plural}"

/-- The lines of the report of `result`. -/
def Result.lines (result : Result) : Array String :=
  #[s!"Checked the implementation of {count result.criterionCount "criterion" "criteria"} at modelChecked or proved and of {count result.termCount "term" "terms"} with a declaration."] ++
    result.criteria.map (fun c => s!"error: {c.fullName} is at {c.level.text}, but no implementation follows a predicate, a function or an action that its propositions write, or an action of a model whose property writes none, with `follows`") ++
    result.unfollowed.map (fun l => s!"error: {privateToUserName l.decl} is linked to the term {l.term}, but no implementation follows it with `follows`") ++
    result.unreferenced.map (s!"error: no acceptance criterion refers to the term {·.name}") ++
    result.repeated.map (fun (t, decls) => s!"error: the term {t.name} is linked more than once, to {commaSeparated (decls.map privateToUserName)}: one declaration represents a term in all specs") ++
    result.unrepresented.map (fun (t, criteria) => s!"error: no spec links a declaration to the term {t.name} with `formalizes`, but criteria at modelChecked or proved refer to it: {commaSeparated (criteria.map (·.fullName))}") ++
    result.unused.map (fun (t, criteria) => s!"error: no proposition that formalizes these criteria uses the declaration of the term {t.name}, to which they refer: {commaSeparated (criteria.map (·.fullName))}; a criterion may speak of another concept than the term, which needs a term of its own")

end Kukw.MissingLinks

end
