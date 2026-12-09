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
number used in the area so far, counting the IDs that were withdrawn.
-/
requirement REQ_001 where
  title := "Show the next ID of an area"
  formalLevel := .proved
  acceptance := [
    "`kukw next-id <AREA>`, run at the root of a project, reads the requirements of the modules that the root module `Requirements` of the formal package in `formal/` imports, as they were last built. It does not build them.",
    "It prints the next ID of the area `<AREA>`, and nothing else, as one line on standard output, and exits with status 0.",
    "The number is the highest number among the IDs of the area that are declared or withdrawn, plus one. Gaps between numbers are not filled.",
    "If no ID of the area is declared or withdrawn, the number is `001`.",
    "The number is padded with leading zeros to three digits; the number after `999` is `1000`.",
    "If `<AREA>` is not declared in the modules that it reads, `kukw next-id` prints an error on standard error and exits with status 1.",
    "If the working directory has no formal package in `formal/`, such as in `formal/` itself, `kukw next-id` prints on standard error that it is run at the root of the project, prints nothing on standard output, and exits with status 1."
  ]

/--
Kukw shall let a clarified requirement be withdrawn: its content is removed, and
its ID stays recorded in the module of its area, so that the ID is never
declared again as long as the withdrawal is not removed.
-/
requirement REQ_002 where
  title := "Withdraw a requirement and keep its ID"
  formalLevel := .proved
  acceptance := [
    "A requirement is withdrawn by replacing its declaration with a withdrawal of the same ID in the module of its area; a withdrawal in another module is an error. The doc comment of the withdrawal gives the reason; a withdrawal without a reason is an error.",
    "Declaring a requirement whose ID is withdrawn is an error, also in another module. Withdrawing an ID that is already withdrawn is an error. An ID cannot be both declared and withdrawn.",
    "A withdrawal names an ID of a declared area, in the same form as the ID of a requirement.",
    "A trace link to a withdrawn requirement with `formalizes` is an error.",
    "Withdrawn IDs count when the next ID of an area is computed."
  ]
