module

public import Lean
public meta import Veil

/-!
# The Veil model that is being elaborated

What the checks of `Kukw.VeilNames`, `Kukw.VeilState` and `Kukw.VeilDeclarations`, and
the links of `Kukw.TraceLink`, look at.
-/

public meta section

namespace Kukw

open Lean Elab Command

/-- The Veil model that is being elaborated, if there is one. -/
def currentModel? : CommandElabM (Option Veil.Module) :=
  return (Veil.localEnv.getState (← getEnv)).currentModule

end Kukw

end
