module

public import Lean
public import Kukw.VeilModel
public meta import Kukw.VeilModel
public meta import Veil

/-!
# The state that a Veil model gives to its ghost relations

A ghost relation or a property of a model is about a state, which its users do not
write: in `isLeader n`, Veil puts the state together from the names of the components.
When something else has one of these names there, `isLeader n` speaks of another state
than it seems to.

There are many ways in which a name can come to mean something else, so this does not
look at names. It looks at the finished definitions, in which Lean has written out the
state: each component of a state that is put together there must be this component of
some state, and not another value. A declaration of Lean, such as a `def`, has no value
for a parameter of the model that is no type either, such as `size` of `param size : Nat`.
-/

public meta section

namespace Kukw.VeilState

open Lean Elab Command

/-- A field of a structure: the structure, and the number of the field. -/
abbrev Field := Name × Nat

/-- The field whose value `e` is, if it is one, where `bound` tells this for the bound variables. -/
def fieldOf? (env : Environment) (bound : List (Option Field)) (e : Expr) : Option Field :=
  match e.cleanupAnnotations with
  | .bvar i => bound[i]?.join
  | .proj struct i _ => some (struct, i)
  | e => do
    let .const name _ := e.getAppFn | none
    let info ← env.getProjectionFnInfo? name
    return (info.ctorName.getPrefix, info.i)

/-- Whether a structure or its constructor with the type `type` has, among its first `count` parameters, one that is neither a type nor an instance of a class. -/
def hasValueParameter (env : Environment) (type : Expr) (count : Nat) : Bool :=
  match count, type with
  | count + 1, .forallE _ domain body _ =>
    !(domain.getForallBody.isSort || domain.getForallBody.getAppFn.constName?.any (isClass env)) ||
      hasValueParameter env body count
  | _, _ => false

/--
Whether `e` puts a theory or a state of the Veil model `model` together from something
else than its components, as Veil does when another thing has the name of one: a value
with a variable, or with a constant that has the name of the component. Lean may have
converted it, such as from `Fin n` to `Nat`. Any other value, such as `true` in
`{ leader := true }`, is one that the source has written itself. `inLean` is whether `e`
is in a declaration of Lean, where no value of a parameter of the model is known.
-/
def isOtherState (env : Environment) (model : Name) (inLean : Bool) (bound : List (Option Field)) (e : Expr) : Bool := Option.isSome do
  let e := e.cleanupAnnotations
  let .const name _ := e.getAppFn | none
  let some (.ctorInfo ctor) := env.find? name | none
  guard ([model ++ Veil.theoryName, model ++ Veil.stateName].contains (privateToUserName ctor.induct))
  let names := getStructureFields env ctor.induct
  if inLean && hasValueParameter env ctor.type ctor.numParams then return 0
  (List.range ctor.numFields).find? fun i => Option.isSome do
    let value ← e.getAppArgs[ctor.numParams + i]?
    let isNamedLike (constant : Name) := constant.componentsRev.head? == names[i]?
    guard (fieldOf? env bound value != some (ctor.induct, i) && (value.hasLooseBVars || value.getUsedConstants.any isNamedLike))

/--
A definition of the Veil model `model` in `takers` to which `e` gives a state that
`isOtherState` tells, if there is one. Veil opens a state with `casesOn`, which binds
its components, and `let` gives another name to one.
-/
partial def misled? (env : Environment) (model : Name) (takers : NameSet) (inLean : Bool) (e : Expr) (bound : List (Option Field) := []) : Option Name :=
  let visit (e : Expr) := misled? env model takers inLean e bound
  let below (e : Expr) (field : Option Field) := misled? env model takers inLean e (field :: bound)
  match e with
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const name _ =>
      if takers.contains name && args.any (isOtherState env model inLean bound) then some (privateToUserName name)
      else match name, env.find? name.getPrefix with
        | .str struct "casesOn", some (.inductInfo info) =>
          -- The arguments are the parameters, the motive, the structure, and what uses its fields.
          (args.mapIdx fun i arg => if isStructure env struct && i == info.numParams + 2 then fields struct arg 0 bound else visit arg).findSome? id
        | _, _ => args.findSome? visit
    | head => visit head <|> args.findSome? visit
  | .lam _ type body _ | .forallE _ type body _ => visit type <|> below body none
  | .letE _ type value body _ => visit type <|> visit value <|> below body (fieldOf? env bound value)
  | .mdata _ e | .proj _ _ e => visit e
  | _ => none
where
  /-- `misled?` for `e`, which binds the fields of `struct` from the field `i` on. -/
  fields (struct : Name) (e : Expr) (i : Nat) (bound : List (Option Field)) : Option Name :=
    match e with
    | .lam _ type body _ => misled? env model takers inLean type bound <|> fields struct body (i + 1) (some (struct, i) :: bound)
    | e => misled? env model takers inLean e bound

/-- The declaration with a place in the source that `name` is, or that it is a part of: Lean keeps the body of a recursive `def`, or the default of a field, in a constant below the declaration. -/
def declarationOf? (env : Environment) (name : Name) : Option Name :=
  if (declRangeExt.find? env name).isSome then some name
  else match name with
    | .str whole _ | .num whole _ => declarationOf? env whole
    | .anonymous => none

/--
The declarations of this file that give a definition of the Veil model `model` another
state than one of the model, with this definition. Those of Veil have no
place in the source. What Veil derives from them, such as `<action>.ext.wp`, is not
looked at, because the state is written in another way there. A proof does not matter:
of a theorem, this looks at the statement only, and not at what Lean keeps apart from a
proof, such as the body of a recursive one.
-/
def misledDeclarations (env : Environment) (model : Name) : Array (Name × Name) :=
  let states := [model ++ Veil.theoryName, model ++ Veil.stateName]
  let declared := env.constants.map₂.toList.toArray
  -- Veil gives these the theory and the state as variables, together with the parameters of the model.
  let hasState (info : ConstantInfo) := info.type.getUsedConstants.any fun c => c == ``IsSubReaderOf || c == ``IsSubStateOf
  let takers := declared.foldl (init := {}) fun (takers : NameSet) (name, info) =>
    if (privateToUserName name).getPrefix == model && hasState info then takers.insert name else takers
  -- By the names that the source has: a part can be private where the whole is not.
  let found := declared.foldl (init := ({} : NameMap (Name × Name))) fun found (name, info) => Option.getD (dflt := found) do
    let userName := privateToUserName name
    let isOfVeil := userName.getPrefix == model || userName matches .str _ "ext"
    let declaration ← declarationOf? env name <|> if isOfVeil then some name else none
    let isTheorem (name : Name) := env.find? name matches some (.thmInfo _)
    guard (name == declaration || !(isTheorem name || isTheorem declaration))
    let parts := if isTheorem name then [info.type] else info.type :: (info.value? (allowOpaque := true)).toList
    let parts := parts.filter fun e => e.getUsedConstants.any fun c => states.contains (privateToUserName c.getPrefix)
    return found.insert (privateToUserName declaration) (declaration, ← parts.findSome? (misled? env model takers (!hasState info) ·))
  -- One mistake in a `structure` is also one of its constructor and its fields.
  let found := found.toArray.filter fun (name, _) => !found.contains name.getPrefix
  (found.qsort (·.1.toString < ·.1.toString)).map (·.2)

/-- What is wrong with the declaration `name`, which gives another state to the definition `taker` of the Veil model `model`, and what to do. -/
def message (model name taker : Name) : MessageData :=
  let name := privateToUserName name
  m!"'{name}' does not give '{taker}' the state of the Veil model {model}: something else has the name of a component of the state or of a parameter there, so that '{name}' says something else than it seems to. Give this another name, declare '{name}' with a command of Veil, such as `ghost relation`, or give the theory and the state to '{taker}' as variables"

/-- What is wrong with the states that the Veil model `mod` gives to its definitions, for a link with a formula, if there is something. -/
def problem? (mod : Veil.Module) : CommandElabM (Option MessageData) :=
  return (misledDeclarations (← getEnv) mod.name)[0]?.map fun (name, taker) => message mod.name name taker

-- kukw: implements TRACE_001
/--
Reports, at the end of the file, what `misledDeclarations` finds in each Veil model of
the file, where it is declared. No `#guard_msgs` can be in front of the end of the file.
A model in which `Kukw.VeilNames` has found a name is left out, because this can be the
same mistake.
-/
def veilStateLinter : Linter where
  run stx := do
    unless Parser.isTerminalCommand stx do return
    let env ← getEnv
    let models := env.constants.map₂.toList.filterMap fun (name, _) =>
      let model := (privateToUserName name).getPrefix
      if privateToUserName name == model ++ Veil.theoryName && env.contains (model ++ Veil.stateName) then some model else none
    let fileMap ← getFileMap
    let found ← findingsUntilNow
    for model in models do
      if found.any fun found => found.model == model && found.what matches .name _ then continue
      for (name, taker) in misledDeclarations env model do
        let start := (declRangeExt.find? env name).map fun ranges => fileMap.ofPosition ranges.range.pos
        logErrorAt (start.elim stx fun start => .atom (.synthetic start start) "") (message model name taker)

initialize addLinter veilStateLinter

end Kukw.VeilState

end
