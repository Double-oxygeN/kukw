module

public import Lean

/-!
# The variables that Veil binds in a model: data

This data is recorded, not written by hand: `KukwTest.VeilNames` records it from a
model, checks that this file agrees, and prints the list when it does not. It
changes only when Veil changes, or when that model uses more of Veil.
-/

public section

namespace Kukw.VeilNames

open Lean

-- kukw: implements TRACE_001.variable_names
/-- The names of the variables that Veil binds around what the source writes, or that it means where the source has bound others, without those that start with `__veil_` or that it names after a component of the state. -/
def veilVariables : List Name :=
  [
    `r₀,
    `st,
    `st',
    `s₀,
    `s₁,
    `th,
    `ρ,
    `ρ_sub,
    `σ,
    `σ_inhabited,
    `σ_sub,
    `χ,
    `χ_rep,
    `χ_rep_lawful]

end Kukw.VeilNames

end
