module

public import Lean
public meta import Veil

/-!
# The Veil model that is being elaborated

The current model, and what the checks of `Kukw.VeilNames` and
`Kukw.VeilDeclarations` find wrong in it. These checks are linters, which look at each
command of a model. `#guard_msgs` can drop their errors and those of Veil, so what they
find is also kept for `formalizes`, which links no formula of such a model.
-/

public meta section

namespace Kukw

open Lean Elab Command

/-- The Veil model that is being elaborated, if there is one. -/
def currentModel? : CommandElabM (Option Veil.Module) :=
  return (Veil.localEnv.getState (← getEnv)).currentModule

/-- What is wrong with a Veil model, so that it may say something else than its source seems to say. -/
inductive Finding.What where
  /-- A name that may mean something else than it seems to. -/
  | name (name : Name)
  /-- A command with an error, or one that declares something after a link with a formula, with its first line. -/
  | command (text : String)
  /-- A `veil module` with the name of a model that has a state already. -/
  | openedAgain
  /-- A command of Veil's `program`, with its keyword. -/
  | program (keyword : String)
  deriving Inhabited

/-- What a linter has found in a command of a Veil model. -/
structure Finding where
  /-- The full name of the model. -/
  model : Name
  /-- What is wrong. -/
  what : Finding.What
  /-- Where the command ends in the source. -/
  stop : String.Pos.Raw
  /-- The hash of the source up to there. The editor reads a file again when it changes, and what was found in another version of the source does not count. -/
  source : UInt64
  /-- Whether the command comes after a link with a formula, which could not see it. -/
  isAfterLink : Bool := false
  deriving Inhabited

/-- The hash of the source `source` up to `stop`. -/
def sourceHash (source : String) (stop : String.Pos.Raw) : UInt64 :=
  hash (String.Pos.Raw.extract source 0 stop)

/-- What the linters have found. Linters cannot change the environment. -/
initialize findingsRef : IO.Ref (Array Finding) ← IO.mkRef #[]

/-- Keeps what a linter has found in the command `stx` of the Veil model `mod`. -/
def keepFinding (mod : Veil.Module) (stx : Syntax) (what : Finding.What) (isAfterLink := false) : CommandElabM Unit := do
  let source := (← getFileMap).source
  let stop := stx.getTailPos?.getD source.rawEndPos
  findingsRef.modify (·.push { model := mod.name, what, stop, source := sourceHash source stop, isAfterLink })

/--
What the linters have found in this version of the source, in its order, for the
commands before the current one and maybe for others. The linters run beside the
commands that follow, and Lean keeps what they find for its log as tasks, which are
done when the linters are. Linters of several commands can run at the same time, and
keep what they find in any order.
-/
def findingsUntilNow : CommandElabM (Array Finding) := do
  for task in (← get).codeQualityEntryTasks do discard <| IO.wait task
  let source := (← getFileMap).source
  return ((← findingsRef.get).filter fun found => found.source == sourceHash source found.stop).insertionSort (·.stop < ·.stop)

/--
What the linters have found in the model `mod` before the command that is being
elaborated. When the editor reads a file again, what they have found after this
command is still there, and does not count yet.
-/
def findingsBefore (mod : Veil.Module) : CommandElabM (Array Finding) := do
  let start := (← getRef).getPos?.getD (← getFileMap).source.rawEndPos
  return (← findingsUntilNow).filter fun found => found.model == mod.name && found.stop ≤ start

end Kukw

end
