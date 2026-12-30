module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.AxiomCheck

/-!
# Finding the declarations that code can follow, and the words of the propositions

`Kukw.FollowedDeclarations.ofLink` finds, for a link of a spec to an acceptance
criterion:

* the declarations of the formal base that code can name after `follows`: the
  definitions and the types that the claim of the link uses, and the actions and the
  components of the Veil model of a linked property. `kukw check-links` compares the
  names after `follows` with them;
* the words of the claim: the declarations of the formal base that its text writes.
  `kukw show-requirements` shows them;
* those that show that the criterion is implemented: the predicates, the functions
  and the actions among the words, or every action of the model of a property that
  writes none.
-/

public section

namespace Kukw.FollowedDeclarations

open Lean

/-- Whether a value of the type `type` is a type, for all parameters: a proposition is none, and neither is a predicate. -/
private def givesType : Expr → Bool
  | .forallE _ _ body _ => givesType body
  | .mdata _ e => givesType e
  | .sort level => !level.normalize.isZero
  | _ => false

/-- Whether the declaration `name` of `env` is a type, or a function that gives one, such as a `ghost function` of a Veil model. -/
def isType (env : Environment) (name : Name) : Bool :=
  (env.find? name).any (givesType ·.type)

/--
Whether code can follow the declaration `name` of `env`: a type, a function, a
predicate or another definition of the formal base, whose declarations `isOwn` finds,
but no theorem, no property, no assumption and no trusted invariant of a Veil model, no
field and no constructor, and nothing that only Veil names, such as the class of an `enum`. Of what Lean generates, names that are internal to Lean,
recursors such as `casesOn` and `noConfusion` are left out, but not others, such as
`ctorIdx`, which no comment names.
-/
def isFollowable (env : Environment) (isOwn : Name → Bool) (name : Name) : Bool :=
  isOwn name && !(privateToUserName name).isInternalDetail && !isVeilInternal env name &&
    !isAuxRecursor env name && !isNoConfusion env name && !env.isProjectionFn name &&
    (veilPropertyModel? env name).isNone && (veilTemporalModel? env name).isNone &&
    (veilAssumptionModel? env name).isNone &&
    (env.find? name).any fun info => info.isDefinition || info matches .opaqueInfo _ | .inductInfo _

/-- The declarations that the declaration `name` of the formal base of `env` names: in the type and the value of a definition, and in the constructors of a structure or an inductive type or predicate, such as in the constraint of a field. -/
private def namesIn (env : Environment) (isOwn : Name → Bool) (name : Name) : Array Name :=
  if !isOwn name then #[] else
    match env.find? name with
    | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
    | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
    | some (.inductInfo i) => i.ctors.toArray.flatMap fun c => (env.find? c).elim #[] (·.type.getUsedConstants)
    | _ => #[]

/-- The declarations of `env` that `names` name directly or through the definitions and the types of the formal base, however deep. -/
private partial def reached (env : Environment) (isOwn : Name → Bool) (names : Array Name) : NameSet :=
  go names.toList {}
where
  /-- Adds what `pending` reaches to `seen`. -/
  go (pending : List Name) (seen : NameSet) : NameSet :=
    match pending with
    | [] => seen
    | name :: rest =>
      if seen.contains name then go rest seen
      else go ((namesIn env isOwn name).toList ++ rest) (seen.insert name)

/-- What code can follow of a Veil model whose property formalizes a criterion. -/
structure ModelParts where
  /-- Its actions, without what initializes it. -/
  actions : Array Name := #[]
  /-- What initializes it, and the components of its state and its theory, as `componentName?` names them. -/
  others : Array Name := #[]

/-- The name of what initializes a Veil model, below the name of the model. It is `Veil.initializerName`, which is written here so that this module does not import Veil; the tests check that they agree. -/
def veilInitializerName : Name := `initializer

/--
The actions, the initializers and the components of the Veil models of `env`, by the
names of the models. Veil defines the transition of each action below its name; the
tests check that it is found.
-/
def modelParts (env : Environment) (isOwn : Name → Bool) : NameMap ModelParts :=
  env.constants.fold (init := {}) fun map name _ =>
    let add (model : Name) (f : ModelParts → ModelParts) := map.insert model (f ((map.find? model).getD {}))
    match name with
    | .str (.str action "ext") "tr" =>
      if !(isOwn name && env.contains action) then map
      else if action == action.getPrefix ++ veilInitializerName then
        add action.getPrefix fun parts => { parts with others := parts.others.push action }
      else add action.getPrefix fun parts => { parts with actions := parts.actions.push action }
    | _ =>
      match componentName? env name with
      | some component =>
        if isOwn name then add component.getPrefix fun parts => { parts with others := parts.others.push component } else map
      | none => map

/--
The words of the claim of the link `link`: the declarations of the formal base that the
claim names and that its text writes, each once, in the order in which it first writes
them. A field and a constructor count as their type, unless they are among `represent`,
the declarations that represent a term. A word is one of these, a component of a Veil
model, or a declaration that code can follow, so no theorem is one.
-/
def wordsOf (env : Environment) (isOwn : Name → Bool) (represent : NameSet) (link : TraceLink) : Array Name :=
  let named := link.names.foldl (fun set name => set.insert (typeOfPart env name)) ({} : NameSet)
  link.written.foldl (init := #[]) fun words name =>
    let word := if represent.contains name then name else typeOfPart env name
    let isWord := represent.contains word || isFollowable env isOwn word ||
      -- Lean knows a component of a Veil model by its field.
      (componentField? env word).any isOwn
    if named.contains (typeOfPart env name) && isWord && !words.contains word then words.push word
    else words

/-- What a link of a spec to a criterion lets code follow, and the words of its claim, by the names as a `kukw:` comment writes them. -/
structure Followable where
  /-- The link. -/
  link : TraceLink
  /-- The declarations that code can follow. -/
  all : NameSet
  /-- The words of the claim, in the order in which its text first writes them. -/
  words : Array Name := #[]
  /-- The declarations that show that the criterion is implemented. -/
  shows : NameSet
  deriving Inhabited

/--
What the link `link` lets code follow, where `parts` are those of `modelParts`, and
`represent` are the declarations that represent a term: the
definitions and the types that its claim names, directly or through others, and for a
property the actions, the initializer and the components of its model, or the declaration itself
when it states no claim, such as an action. The predicates, the functions and the actions among the words
of the claim show that the criterion is implemented, and for a property that writes no
action every action of its model. The environment `env` is to be read with the values
that its modules do not export.
-/
def ofLink (env : Environment) (isOwn : Name → Bool) (parts : NameMap ModelParts) (represent : NameSet) (link : TraceLink) : Followable :=
  let add (set : NameSet) (names : Array Name) : NameSet :=
    names.foldl (fun set name => set.insert (privateToUserName name)) set
  let followable (names : NameSet) : NameSet :=
    add {} (names.toArray.filter (isFollowable env isOwn))
  -- What an action contains is no part of a claim that names the action.
  let all := followable (reached env isOwn (link.names.filter (!isVeilAction env ·)))
  let words := wordsOf env isOwn represent link
  let shows := add {} (words.filter fun word => isFollowable env isOwn word && !isType env word)
  let words' := words.map privateToUserName
  match link.linked with
  | .theorem | .modelTheorem => { link, all, words := words', shows }
  | .property _ | .temporal .. =>
    let model := (parts.find? link.decl.getPrefix).getD {}
    { link, all := add (add all model.actions) model.others, words := words'
      shows := if words.any model.actions.contains then shows else add shows model.actions }
  | .modelDeclaration => { link, all := followable (({} : NameSet).insert link.decl), shows := {} }

/--
What each link among `links` lets code follow, as `ofLink` finds it in `env`. `isOwn`
finds the declarations of the formal base.
-/
def ofLinks (env : Environment) (links : Array TraceLink)
    (isOwn : Name → Bool := AxiomCheck.isInFormalBase env) : Array Followable :=
  let env := env.setExporting false
  let parts := modelParts env isOwn
  let represent := (termLinks env).foldl (fun set link => set.insert link.decl) ({} : NameSet)
  links.map (ofLink env isOwn parts represent)

end Kukw.FollowedDeclarations

end
