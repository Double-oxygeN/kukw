module

/-!
A theorem for the tests of `formalizes` in `KukwTest.TraceLink`, declared in a
module of its own, so that the tests link a theorem of an imported module.
-/

/-- The successor of a number is greater than it. -/
public theorem importedLtSucc (n : Nat) : n < n + 1 := Nat.lt_succ_self n
