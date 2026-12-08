module

public import Kukw.Requirement

/-!
# Requirements: management of requirements

The requirements on how Kukw declares, identifies and withdraws requirements.
-/

/-- The management of requirements: how they are declared, identified and withdrawn. -/
requirement_area REQ

/--
Kukw shall show the ID to give to the next requirement of a declared requirement
area: the prefix of the area, an underscore, and the number after the highest
number used in the area so far, counting the requirements that were withdrawn.
-/
requirement REQ_001 where
  title := "Show the next ID of an area"
  formalLevel := .proved
  acceptance := [
    "`kukw next-id <AREA>`, run in the formal package of a project, prints the next ID of the area `<AREA>` on standard output and exits with status 0.",
    "The number is the highest number among the requirements of the area that are declared or withdrawn, plus one. Gaps between numbers are not filled.",
    "If the area has no declared or withdrawn requirement, the number is `001`.",
    "The number is padded with leading zeros to three digits; the number after `999` is `1000`.",
    "If `<AREA>` is not a declared area, `kukw next-id` prints an error on standard error and exits with status 1."
  ]

/--
Kukw shall let a clarified requirement be withdrawn: its content is removed, and
its ID stays recorded in the module of its area, so that the ID is never
declared again.
-/
requirement REQ_002 where
  title := "Withdraw a requirement and keep its ID"
  formalLevel := .proved
  acceptance := [
    "A requirement is withdrawn by replacing its declaration with a withdrawal of the same ID in the module of its area. The doc comment of the withdrawal gives the reason.",
    "Declaring a requirement whose ID is withdrawn is an error, also in another module. Withdrawing an ID that is already withdrawn is an error. An ID cannot be both declared and withdrawn.",
    "A withdrawal names an ID of a declared area, in the same form as the ID of a requirement.",
    "A trace link to a withdrawn requirement with `formalizes` is an error.",
    "Withdrawn IDs count when the next ID of an area is computed.",
    "A withdrawal is never removed."
  ]
