module

/-!
A theorem and a definition for the tests of `formalizes` in
`KukwTest.TraceLink`, declared in a module of their own, so that the tests link
declarations of an imported module.
-/

/-- The successor of a number is greater than it. -/
public theorem importedLtSucc (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-- A definition that is not `@[expose]`, so that its value is not exported. -/
public def importedOne : Nat := 1
