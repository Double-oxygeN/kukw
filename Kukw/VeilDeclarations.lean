module

public import Lean
public import Kukw.VeilModel
public meta import Kukw.VeilModel
public meta import Veil

/-!
# The declarations of a Veil model

Veil proves nothing about what is not in the model. It leaves an action out without an
error when the scope in which the action is declared ends, and it writes declarations
that the source does not have for a `program`. So a link with a formula is an error for
such a model.
-/

public meta section

namespace Kukw.VeilDeclarations

open Lean Elab Command

-- kukw: implements TRACE_001.no_lost_declaration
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

-- kukw: implements TRACE_001.no_program
/--
Whether the Veil model `mod` has a `program`. From it, Veil writes the plain commands
that make the model, such as `ghost relation halted (n : node)`, in the scope of the
model, with names and declarations that are not in the source. So a component `n` of the
state changes what `halted` means. `#desugar_program` prints the plain commands. When
they are in the source instead, everything here looks at them.

Each `program` makes a component `pc` of the state, of the type `pc_label`. Only one that
is in the source itself has a place there of its own.
-/
def hasProgram (mod : Veil.Module) : Bool :=
  mod._declarations.contains `pc_label && mod.signature.any fun component =>
    component.name == `pc && !(component.userSyntax.getHeadInfo matches .original ..)

/-- What is wrong with the declarations of the model `mod` for a link with a formula that is being elaborated, if there is something. -/
def problem? (mod : Veil.Module) : CommandElabM (Option MessageData) := do
  let lost := lostActions (← getEnv) mod
  unless lost.isEmpty do return some (lostActionsMessage mod lost)
  unless hasProgram mod do return none
  return some m!"the Veil model {mod.name} has a `program`, and Veil writes declarations for it that the source does not have, so that the model may say something else than it seems to: put `#desugar_program` after the `program`, and replace its `network`, `message`, `var` and `program` by the plain commands that Veil prints"

-- kukw: implements TRACE_001.no_lost_declaration
/-- Reports, at `#gen_spec`, the actions that the model has lost. -/
def veilDeclarationsLinter : Linter where
  run stx := do
    let some mod ← currentModel? | return
    if (stx.find? (·.isOfKind ``Veil.genSpec)).isSome then
      let lost := lostActions (← getEnv) mod
      unless lost.isEmpty do logErrorAt stx (lostActionsMessage mod lost)

initialize addLinter veilDeclarationsLinter

end Kukw.VeilDeclarations

end
