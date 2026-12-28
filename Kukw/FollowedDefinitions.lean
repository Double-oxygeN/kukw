module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.AxiomCheck

/-!
# Finding the definitions that code can follow

`Kukw.FollowedDefinitions.ofLink` finds, for a link of a spec to an acceptance
criterion, the definitions of the formal base that code that implements the
criterion can name after `follows`: those that the claim of the link uses, and the
actions of the Veil model of a linked property. `kukw check-links` compares the
names after `follows` with them.
-/

public section

namespace Kukw.FollowedDefinitions

open Lean

-- kukw: implements TRACE_005.not_followed
/-- Whether a value of the type `type` is a type, for all parameters: a proposition is none, and neither is a predicate. -/
private def givesType : Expr → Bool
  | .forallE _ _ body _ => givesType body
  | .mdata _ e => givesType e
  | .sort level => !level.normalize.isZero
  | _ => false

/--
Whether code can follow the declaration `name` of `env`: a function, a predicate or
another definition of the formal base, whose declarations `isOwn` finds, but no
theorem, no property and no trusted invariant of a Veil model, no type, no field and
no constructor. Of what Lean generates, names that are internal to Lean, recursors such as `casesOn` and
`noConfusion` are left out, but not others, such as `ctorIdx`, which no comment names.
-/
def isDefinition (env : Environment) (isOwn : Name → Bool) (name : Name) : Bool :=
  isOwn name && !(privateToUserName name).isInternalDetail &&
    !isAuxRecursor env name && !isNoConfusion env name && !env.isProjectionFn name &&
    (veilPropertyModel? env name).isNone && (veilTemporalModel? env name).isNone &&
    match env.find? name with
    | some info => (info.isDefinition || info matches .opaqueInfo _ | .inductInfo _) && !givesType info.type
    | none => false

-- kukw: implements TRACE_005.followed_definitions
/-- The declarations that the declaration `name` of the formal base of `env` names: in the value of a definition, and in the constructors of a structure or an inductive type or predicate, such as in the constraint of a field. -/
private def namesIn (env : Environment) (isOwn : Name → Bool) (name : Name) : Array Name :=
  if !isOwn name then #[] else
    match env.find? name with
    | some (.defnInfo d) => d.value.getUsedConstants
    | some (.opaqueInfo o) => o.value.getUsedConstants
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

-- kukw: implements TRACE_005.followed_model
/--
The actions of the Veil models of `env`, and what initializes them, by the names of
the models. Veil defines the transition of each below its name, and this name is
written here so that this module does not import Veil; the tests check that it is
found.
-/
def modelActions (env : Environment) (isOwn : Name → Bool) : NameMap (Array Name) :=
  env.constants.fold (init := {}) fun map name _ =>
    match name with
    | .str (.str action "ext") "tr" =>
      if isOwn name && env.contains action then
        map.insert action.getPrefix (((map.find? action.getPrefix).getD #[]).push action)
      else map
    | _ => map

-- kukw: implements TRACE_005.followed_definitions, TRACE_005.followed_model
/--
The definitions that the link `link` lets code follow, by their names as a `kukw:`
comment writes them, where `actions` are those of `modelActions`: those that its
claim names, directly or through definitions and types, and for a property the actions of its
model, or the declaration itself when it states no claim, such as an action. The
environment `env` is to be read with the values that its modules do not export.
-/
def ofLink (env : Environment) (isOwn : Name → Bool) (actions : NameMap (Array Name)) (link : TraceLink) : NameSet :=
  let ofModel := (actions.find? link.decl.getPrefix).getD #[]
  let candidates := match link.linked with
    | .theorem | .modelTheorem => reached env isOwn link.names
    | .property _ | .temporal .. => ofModel.foldl NameSet.insert (reached env isOwn link.names)
    | .modelDeclaration => ({} : NameSet).insert link.decl
  candidates.foldl (init := {}) fun set name =>
    if isDefinition env isOwn name then set.insert (privateToUserName name) else set

/--
The definitions that each link among `links` lets code follow, as `ofLink` finds them
in `env`. `isOwn` finds the declarations of the formal base.
-/
def ofLinks (env : Environment) (links : Array TraceLink)
    (isOwn : Name → Bool := AxiomCheck.isInFormalBase env) : Array (TraceLink × NameSet) :=
  let env := env.setExporting false
  let actions := modelActions env isOwn
  links.map fun link => (link, ofLink env isOwn actions link)

end Kukw.FollowedDefinitions

end
