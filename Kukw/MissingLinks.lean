module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck
public import Kukw.FollowedDefinitions

/-!
# Finding the links that are missing or repeated

`Kukw.MissingLinks.check` finds, from the formal base of a project and the
`kukw:` comments of its implementation:

* the acceptance criteria, at every verification level, and the terms of the
  glossary that no comment names after `implements`;
* the types that a spec links to a term and that no comment names after
  `follows`;
* the terms that no acceptance criterion refers to, directly or through the
  definitions of other terms;
* the terms to which the specs link more than once, which `formalizes` rejects
  only where it sees the other link;
* the terms without a type that a criterion at `modelChecked` or `proved` refers
  to in its own text;
* the terms that such a criterion refers to and whose type none of the propositions
  that formalize it uses;
* the comments that name such a criterion after `implements`, but after `follows` no
  definition that it lets the code follow.

`kukw check-links` reports them, and `kukw show-requirements` shows them for the
requirements that it shows. A comment of a wrong form names nothing.
-/

public section

namespace Kukw.MissingLinks

open Lean
open Kukw.TraceCommentCheck (Comment Location)

/-! ## The terms that criteria refer to -/

-- kukw: implements VIEW_001.terms_shown, TRACE_007.unreferenced_term; follows Glossary.reachedTerms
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

/-- The reference names of the terms that the slots of the criteria `criteria` refer to. -/
def referencesOf (criteria : Array Criterion) : List Name :=
  criteria.toList.flatMap (·.pattern.slots.flatMap (·.terms))

-- kukw: implements TRACE_007.unreferenced_term; follows MissingLinks.unreferencedTerms
/-- The terms among `glossary` that no criterion among `criteria` refers to, directly or through the definitions of other terms. -/
def unreferencedTerms (glossary : Array GlossaryTerm) (criteria : Array Criterion) : Array GlossaryTerm :=
  let reached := reachedTerms glossary (referencesOf criteria)
  glossary.filter fun t => !reached.any (·.name == t.name)

/-! ## What no implementation names -/

-- kukw: implements TRACE_007.missing_implementation, TRACE_007.unimplemented_term, VIEW_001.missing_links; follows MissingLinks.implementedBy, MissingLinks.implementedTermsBy
/-- What the well-formed `implements` comments among `comments` name after `implements`: criteria, by their full names, and terms, by their reference names. -/
def implemented (comments : Array Comment) : NameSet :=
  comments.foldl (init := {}) fun set c =>
    match c.read with
    | .ok { kind := .implements, references, .. } => references.foldl NameSet.insert set
    | _ => set

-- kukw: implements TRACE_007.unfollowed_definition, VIEW_001.missing_links; follows MissingLinks.followedBy
/-- What the well-formed `implements` comments among `comments` name after `follows`. -/
def followed (comments : Array Comment) : NameSet :=
  comments.foldl (init := {}) fun set c =>
    match c.read with
    | .ok { kind := .implements, declarations, .. } => declarations.foldl NameSet.insert set
    | _ => set

-- kukw: implements TRACE_007.missing_implementation, VIEW_001.missing_links; follows MissingLinks.missingImplementations
/-- The criteria among `criteria` that no well-formed `implements` comment among `comments` names, whatever their level is. -/
def missingImplementations (criteria : Array Criterion) (comments : Array Comment) : Array Criterion :=
  let named := implemented comments
  criteria.filter (!named.contains ·.fullName)

-- kukw: implements TRACE_007.unimplemented_term, VIEW_001.missing_links; follows MissingLinks.unimplementedTerms
/-- The terms among `terms` that no well-formed `implements` comment among `comments` names. -/
def unimplementedTerms (terms : Array GlossaryTerm) (comments : Array Comment) : Array GlossaryTerm :=
  let named := implemented comments
  terms.filter (!named.contains ·.name)

-- kukw: implements TRACE_007.unfollowed_definition, VIEW_001.missing_links; follows MissingLinks.unfollowedDefinitions
/-- The links among `links` of a term to a declaration that no well-formed `implements` comment among `comments` names after `follows`. -/
def unfollowedDefinitions (links : Array TermLink) (comments : Array Comment) : Array TermLink :=
  let named := followed comments
  links.filter fun l => !named.contains (privateToUserName l.decl)

/-! ## The types of terms -/

-- kukw: implements TRACE_007.several_types; follows MissingLinks.severalTypes
/-- The terms among `terms` to which more than one of `links` links, each with the types that are linked to it. -/
def severalTypes (terms : Array GlossaryTerm) (links : Array TermLink) : Array (GlossaryTerm × Array Name) :=
  terms.filterMap fun t =>
    let types := (links.filter (·.term == t.name)).map (·.decl)
    if types.size > 1 then some (t, types) else none

-- kukw: implements TRACE_007.untyped_term, VIEW_001.missing_links; follows MissingLinks.untypedTerms
/--
The terms among `terms` to which none of `links` links a type and to which a
criterion among `criteria` at `modelChecked` or `proved` refers in its own text,
each with these criteria.
-/
def untypedTerms (terms : Array GlossaryTerm) (links : Array TermLink) (criteria : Array Criterion) :
    Array (GlossaryTerm × Array Criterion) :=
  let formal := criteria.filter (·.level matches .modelChecked | .proved)
  terms.filterMap fun t =>
    let needing := formal.filter fun c => (referencesOf #[c]).contains t.name
    if needing.isEmpty || links.any (·.term == t.name) then none else some (t, needing)

-- kukw: implements TRACE_007.unused_type, TRACE_007.type_use; follows MissingLinks.claimsOf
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

-- kukw: implements TRACE_007.unused_type, TRACE_007.type_use; follows MissingLinks.uses
/--
Whether the claim of the link `link` uses the type `type`: it names the type, or a
declaration in whose own type, as `signature` gives the names in it, the type occurs.
-/
def uses (signature : Name → Array Name) (link : TraceLink) (type : Name) : Bool :=
  link.names.any fun name => name == type || (signature name).contains type

-- kukw: implements TRACE_007.unused_type, VIEW_001.missing_links; follows MissingLinks.unusedTypes
/--
The terms among `terms` to which one of `termLinks` links a type, each with the
criteria among `criteria` that refer to the term in their own text and of whose
claims among `links` none uses a type of the term. A criterion without a claim is
not among them, and neither is one below `modelChecked`.
-/
def unusedTypes (signature : Name → Array Name) (terms : Array GlossaryTerm) (termLinks : Array TermLink)
    (criteria : Array Criterion) (links : Array TraceLink) : Array (GlossaryTerm × Array Criterion) :=
  let claimed := criteria.filterMap fun c =>
    let claims := claimsOf links c
    if claims.isEmpty then none else some (c, referencesOf #[c], claims)
  terms.filterMap fun t =>
    let types := (termLinks.filter (·.term == t.name)).map (·.decl)
    let unusing := claimed.filter fun (_, references, claims) =>
      references.contains t.name && !claims.any fun l => types.any (uses signature l)
    if types.isEmpty || unusing.isEmpty then none else some (t, unusing.map (·.1))

-- kukw: implements TRACE_007.type_use
/--
The names in the type of each declaration of `env`. The environment is read with
the declarations that their modules do not export.
-/
def signatures (env : Environment) : Name → Array Name :=
  let env := env.setExporting false
  fun name => (env.find? name).elim #[] (·.type.getUsedConstants)

/-! ## The definitions that code follows -/

-- kukw: implements TRACE_007.missing_follows, VIEW_001.missing_links; follows MissingLinks.missingFollows
/--
The comments among `comments` that name a criterion among `criteria` after
`implements`, but after `follows` none of the definitions that the links to it let
the code follow, each with the criterion. `followable` are the links of the specs, each
with the definitions that it lets the code follow. A criterion without a claim is
not among them, and neither is one below `modelChecked`.
-/
def missingFollows (followable : Array (TraceLink × NameSet)) (criteria : Array Criterion) (comments : Array Comment) :
    Array (Location × Criterion) :=
  let links := followable.map (·.1)
  let claimed : NameMap (Criterion × NameSet) := criteria.foldl (init := {}) fun map c =>
    if (claimsOf links c).isEmpty then map else
      let names := followable.foldl (init := {}) fun set (l, names) =>
        if l.criterion == c.fullName then names.foldl NameSet.insert set else set
      map.insert c.fullName (c, names)
  comments.flatMap fun x =>
    match x.read with
    | .ok { kind := .implements, references, declarations } =>
      references.toList.eraseDups.toArray.filterMap fun ref => do
        let (c, names) ← claimed.find? ref
        if declarations.any names.contains then none else some (x.loc, c)
    | _ => #[]

/-! ## The check -/

/-- What `check` found. -/
structure Result where
  /-- The number of criteria whose implementation it checked. -/
  criterionCount : Nat := 0
  /-- The number of terms whose implementation it checked. -/
  termCount : Nat := 0
  /-- The criteria that no implementation is linked to. -/
  criteria : Array Criterion := #[]
  /-- The terms that no implementation is linked to. -/
  terms : Array GlossaryTerm := #[]
  /-- The links to terms whose type no implementation follows. -/
  definitions : Array TermLink := #[]
  /-- The terms that no criterion refers to. -/
  unreferenced : Array GlossaryTerm := #[]
  /-- The terms to which the specs link more than once, with the types that are linked to them. -/
  repeated : Array (GlossaryTerm × Array Name) := #[]
  /-- The terms without a type that criteria at `modelChecked` or `proved` refer to, with these criteria. -/
  untyped : Array (GlossaryTerm × Array Criterion) := #[]
  /-- The terms whose type no claim of a criterion that refers to them uses, with these criteria. -/
  unused : Array (GlossaryTerm × Array Criterion) := #[]
  /-- The comments that follow no definition of a criterion at `modelChecked` or `proved` that they name, with the criterion. -/
  unfollowing : Array (Location × Criterion) := #[]
  deriving Repr, Inhabited

/-- Whether the check passed. -/
def Result.isOk (result : Result) : Bool :=
  result.criteria.isEmpty && result.terms.isEmpty && result.definitions.isEmpty && result.unreferenced.isEmpty &&
    result.repeated.isEmpty && result.untyped.isEmpty && result.unused.isEmpty &&
    result.unfollowing.isEmpty

/-- Finds the links that the comments `comments` leave out, for the criteria, the terms and the links of the specs of `env`, the terms that no criterion refers to, those with several types or without one that they need, those whose type is not used, and the comments that follow no definition of a criterion. -/
def check (env : Environment) (comments : Array Comment) : Result :=
  let criteria := Kukw.criteria env
  let glossary := glossaryTerms env
  let links := termLinks env
  { criterionCount := criteria.size
    termCount := glossary.size
    criteria := missingImplementations criteria comments
    terms := unimplementedTerms glossary comments
    definitions := unfollowedDefinitions links comments
    unreferenced := unreferencedTerms glossary criteria
    repeated := severalTypes glossary links
    untyped := untypedTerms glossary links criteria
    unused := unusedTypes (signatures env) glossary links criteria (traceLinks env)
    unfollowing := missingFollows (FollowedDefinitions.ofLinks env (traceLinks env)) criteria comments }

/-- `names`, separated by commas. -/
private def commaSeparated (names : Array Name) : String :=
  ", ".intercalate (names.map toString).toList

/-- `n` followed by `singular` when `n` is 1 and by `plural` otherwise. -/
private def count (n : Nat) (singular plural : String) : String :=
  s!"{n} {if n == 1 then singular else plural}"

-- kukw: implements TRACE_007.report
/-- The lines of the report of `result`. -/
def Result.lines (result : Result) : Array String :=
  #[s!"Checked the implementation of {count result.criterionCount "criterion" "criteria"} and {count result.termCount "term" "terms"}."] ++
    result.criteria.map (s!"error: {·.fullName} has no implementation: no comment names it with `implements`") ++
    result.terms.map (s!"error: the term {·.name} has no implementation: no comment names it with `implements`") ++
    result.definitions.map (fun l => s!"error: {privateToUserName l.decl} is linked to the term {l.term}, but no implementation follows it with `follows`") ++
    result.unreferenced.map (s!"error: no acceptance criterion refers to the term {·.name}") ++
    result.repeated.map (fun (t, types) => s!"error: the term {t.name} is linked more than once, to {commaSeparated (types.map privateToUserName)}: one type represents a term in all specs") ++
    result.untyped.map (fun (t, criteria) => s!"error: no spec links a type to the term {t.name} with `formalizes`, but criteria at modelChecked or proved refer to it: {commaSeparated (criteria.map (·.fullName))}") ++
    result.unused.map (fun (t, criteria) => s!"error: no proposition that formalizes these criteria uses the type of the term {t.name}, to which they refer: {commaSeparated (criteria.map (·.fullName))}") ++
    result.unfollowing.map (fun (loc, c) => s!"error: {loc.file}:{loc.line}: `implements` names {c.fullName}, which a spec formalizes, but `follows` names no definition that it lets the code follow: name the one that the code corresponds to, or a criterion at tested when the specs do not cover the code")

end Kukw.MissingLinks

end
