module

public import Veil
public import Kukw.TraceLink
public meta import Kukw.TraceLink.Basic

/-!
A Veil model with a link, for the tests of `KukwTest.VeilNames`, which open it again in
another file. The link stands for one with a formula: only its proofs are looked at.
-/

veil module ZzLinked

individual flag : Bool

#gen_state

end ZzLinked

run_cmd Lean.modifyEnv (Kukw.traceLinkExt.addEntry · {
  requirementId := .anonymous, criterion := .anonymous, decl := `ZzLinked.always
  temporalProof := some #[`ZzLinked.progress._proof] })
