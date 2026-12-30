module

/-!
Theorems and definitions for the tests of `formalizes` in
`KukwTest.TraceLink`, declared in a module of their own, so that the tests link
declarations of an imported module.
-/

/-- The successor of a number is greater than it. -/
public theorem importedLtSucc (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-- A definition that is not `@[expose]`, so that its value is not exported. -/
public def importedOne : Nat := 1

/-- The state of a fictional lamp. -/
public inductive ImportedLamp where | on | off | blinking

/-- A theorem that states a `match` with an alternative for each constructor. -/
public theorem importedMatch (l : ImportedLamp) :
    match l with | .on => True | .off => 0 = 0 | .blinking => 1 = 1 := by
  cases l <;> trivial

/-- A theorem that states a `match` with a `_` alternative. -/
public theorem importedWildcard (l : ImportedLamp) : match l with | .on => True | _ => 0 = 0 := by
  cases l <;> trivial
