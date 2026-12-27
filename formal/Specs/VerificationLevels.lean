module

public import Kukw.TraceLink
public import Requirements.Glossary

/-!
# Spec: the verification levels

The verification levels of acceptance criteria, which the specs that speak of
them share: `CriterionLinks`, `RequirementProofs`, `TraceComments` and
`RequirementView`. Which levels a criterion can give, and how they are read,
is stated by `REQ_006`, whose criteria are at `tested`, so this module states
no theorem.
-/

public section

namespace VerificationLevels

/-- How strongly an acceptance criterion is guaranteed, from the weakest level to the strongest. -/
inductive Level where
  /-- Clarified, and not tested. -/
  | untested
  /-- Tests check the criterion. -/
  | tested
  /-- Properties of a Veil model formalize the criterion, and model checking checks them. -/
  | modelChecked
  /-- A spec formalizes the criterion, and its proofs are complete. -/
  | proved
  deriving DecidableEq

end VerificationLevels

end

formalizes verification_level with VerificationLevels.Level
