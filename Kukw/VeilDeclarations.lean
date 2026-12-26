module

public import Lean
public import Kukw.TraceLink.Basic
public import Kukw.VeilModel
public meta import Kukw.TraceLink.Basic
public meta import Kukw.VeilModel
public meta import Veil

/-!
# The declarations of a Veil model

Veil proves nothing about what is not in the model, and says so only with errors,
which `#guard_msgs` can drop, or not at all. So a link with a formula is an error when
the source of the model has, up to `#gen_spec`, a command with an error, also when the
source declares the same thing correctly later, or when Veil has left out an action.
Nothing is added to the model after such a link.
-/

public meta section

namespace Kukw.VeilDeclarations

open Lean Elab Command

-- kukw: implements TRACE_001
/--
The actions and transitions that the source declares in the Veil model `mod`, but
that the model does not have. Veil keeps the model in the scope of the command, so
one below `set_option … in`, or in a `section` or a `namespace`, is lost when this
scope ends, without an error. Its definitions stay. `<action>.do` and `<action>.ext`
are those that Veil makes for each action, and not for a `procedure`, which works
when it is lost. The type of `<action>.do` names the state of its model, which tells
the actions of `mod` from those of another model, also of `Ring.Small` for `Ring`.
-/
def lostActions (env : Environment) (mod : Veil.Module) : Array Name :=
  let state := mod.name ++ Veil.stateName
  let known := mod.procedures.map (mod.name ++ ·.name)
  let lost := env.constants.map₂.foldl (init := #[]) fun lost name info =>
    match privateToUserName name with
    | .str declared "do" =>
      let hasExternal := env.contains (.str name.getPrefix "ext")
      let isOfModel := info.type.getUsedConstants.any (privateToUserName · == state)
      if hasExternal && isOfModel && !known.contains declared then lost.push declared else lost
    | _ => lost
  lost.qsort (·.toString < ·.toString)

/-- What is wrong with the model `mod` that has lost the actions `lost`, and what to write instead. -/
def lostActionsMessage (mod : Veil.Module) (lost : Array Name) : MessageData :=
  m!"Veil has left {", ".intercalate (lost.map (s!"'{·}'")).toList} out of the model {mod.name}, because the scope in which it is declared has ended: declare it directly in the model, not below `set_option … in` or `open … in`, or in a `section` or a `namespace`"

/--
The first keyword of a command of Veil's `program` in `stx`, if there is one: of
`network`, `message`, `var` or `program`. From these commands, Veil writes the plain
ones that make the model, such as `ghost relation halted (n : node)`, in the scope of
the model, with names and declarations that are not in the source. So a component `n`
of the state changes what `halted` means. `#desugar_program` prints the plain
commands. When they are in the source instead, everything here looks at them.
-/
def programCommand? (stx : Syntax) : Option String := do
  let command ← stx.find? fun s => s.isOfKind ``Veil.networkDeclaration || s.isOfKind ``Veil.Distributed.messageDeclaration ||
    s.isOfKind ``Veil.Distributed.varDeclaration || s.isOfKind ``Veil.Distributed.programDeclaration
  return command[0].getAtomVal.trimAscii.toString

/-- The commands that say what a model does. -/
def declarationKinds : List SyntaxNodeKind :=
  [``Veil.transitionDefinition, ``Veil.initializerDefinition, ``Veil.ghostRelationDefinition,
    ``Veil.ghostFunctionDefinition, ``Veil.stateComponentDeclaration, ``Veil.typeDeclaration,
    ``Veil.enumDeclaration, ``Veil.instanceDeclaration, ``Veil.parameterDeclaration, ``Veil.procedureDefinition,
    ``Veil.procedureDefinitionWithSpec]

/--
What is wrong with the command `stx`, where `mod` is the Veil model after it and
`isAfterLink` tells whether a link with a formula comes before it. Up to `#gen_spec`,
this is any error, except that of a link, which changes no model. After `#gen_spec`, it
is an error of a declaration, or of a property or a `#gen_state`, which Veil can take in
spite of it. After a link, it is any declaration, because nothing is proved about it.

A `veil module` with the name of a model that has a state already counts too. Veil does
not go on with that model: it starts another one, whose definitions cannot replace
those of the first one. So does each command of Veil's `program`, with or without an
error.
-/
def wrongCommand? (mod : Veil.Module) (stx : Syntax) (isAfterLink : Bool) : CommandElabM (Option Finding.What) := do
  let env ← getEnv
  let has (kinds : List SyntaxNodeKind) := (stx.find? fun s => kinds.any s.isOfKind).isSome
  if has [``Veil.moduleDeclaration] && (env.contains (mod.name ++ Veil.stateName) || env.contains (mod.name ++ Veil.theoryName)) then
    return some .openedAgain
  if let some keyword := programCommand? stx then return some (.program keyword)
  let hasErrors := (← get).messages.hasErrors
  let isUpToSpec := mod._specFinalizedAt.isNone || has [``Veil.genSpec]
  let isLink := has [`Kukw.formalizesCmd, `Kukw.formalizesFormulaCmd]
  let isTakenAnyway := has [``Veil.assertionDeclaration, ``Veil.temporalDeclaration, ``Veil.genState]
  let isWrong := if has declarationKinds then hasErrors || isAfterLink
    else hasErrors && !isLink && (isUpToSpec || isTakenAnyway)
  unless isWrong do return none
  let source := (← getFileMap).source
  let text := String.Pos.Raw.extract source (stx.getPos?.getD 0) (stx.getTailPos?.getD source.rawEndPos)
  return some (.command ((text.splitOn "\n").head!.trimAscii.toString))

/-- What is wrong with the model `model`, in which `what` was found before a link with a formula, and what to do. A name is left to `Kukw.VeilNames`. -/
def message? (model : Name) (what : Finding.What) : Option MessageData :=
  match what with
  | .name _ => none
  | .command text =>
    some m!"the Veil model {model} may say something else than its source seems to say, because there is an error for its command `{text}`: correct it or remove it"
  | .openedAgain =>
    some m!"there is a Veil model {model} already, and Veil does not go on with it here, but mixes the two: write the whole model in one `veil module`, or give this one another name"
  | .program keyword =>
    some m!"the Veil model {model} has a `{keyword}`, and Veil writes declarations for its `program` that the source does not have, so that the model may say something else than it seems to: put `#desugar_program` after the `program`, and replace its `network`, `message`, `var` and `program` by the plain commands that Veil prints"

/-- What is wrong with the declarations of the model `mod` for a link with a formula that is being elaborated, if there is something. -/
def problem? (mod : Veil.Module) : CommandElabM (Option MessageData) := do
  let lost := lostActions (← getEnv) mod
  unless lost.isEmpty do return some (lostActionsMessage mod lost)
  return (← findingsBefore mod).findSome? fun found => message? mod.name found.what

/--
Reports, at the end of the file, what `wrongCommand?` finds after a link with a
formula, which could not see it. No `#guard_msgs` can be in front of the end of the
file.
-/
def reportAfterLinks : CommandElabM Unit := do
  for { model, what, stop, isAfterLink, .. } in ← findingsUntilNow do
    unless isAfterLink do continue
    let message? := match what with
      | .command text => some m!"the command `{text}` is in the Veil model {model} after a link with a formula, so nothing is proved about what it declares: write it before the `#gen_spec` of the model, or remove it"
      | what => message? model what
    if let some message := message? then logErrorAt (.atom (.synthetic stop stop) "") message

-- kukw: implements TRACE_001
/--
Keeps what `wrongCommand?` finds in a command of a Veil model, for `formalizes`, and
reports it at the end of the file when it comes after a link. Reports, at `#gen_spec`,
the actions that the model has lost.
-/
def veilDeclarationsLinter : Linter where
  run stx := do
    if Parser.isTerminalCommand stx then reportAfterLinks
    let some mod ← currentModel? | return
    let env ← getEnv
    let isAfterLink := (traceLinks env).any fun link =>
      (link.temporalProof.getD #[]).contains (mod.name ++ progressTheoremName)
    if let some what ← wrongCommand? mod stx isAfterLink then keepFinding mod stx what isAfterLink
    if (stx.find? (·.isOfKind ``Veil.genSpec)).isSome then
      let lost := lostActions env mod
      unless lost.isEmpty do logErrorAt stx (lostActionsMessage mod lost)

initialize addLinter veilDeclarationsLinter

end Kukw.VeilDeclarations

end
