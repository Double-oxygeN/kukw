module

public import Kukw.Requirement

/-!
# Requirements: management of requirements

The requirements on how Kukw declares, identifies and withdraws requirements,
and declares their acceptance criteria.
-/

/-- The management of requirements: how they and their acceptance criteria are declared, and how requirements are identified and withdrawn. -/
requirement_area REQ

/--
Kukw shall show the ID to give to the next requirement of a declared requirement
area: the prefix of the area, an underscore, and the number after the highest
number used in the area so far, counting the IDs that were withdrawn.
-/
requirement REQ_001 where
  title := "Show the next ID of an area"
  formalLevel := .proved
  acceptance
    /-- `kukw next-id <AREA>` reads the requirements of the modules that the root module `Requirements` of the formal base imports. -/
    criterion reads_root_imports formalized
    /-- `kukw next-id <AREA>` is run at the root of a project, and reads the formal base in its directory as it was last built. It does not build it. -/
    criterion reads_last_build tested "where it is run and when it reads the build are at the boundary of the model"
    /-- It prints the next ID of the area `<AREA>`, and nothing else, as one line on standard output, and exits with status 0. -/
    criterion prints_id tested "the output and the exit status are at the boundary of the model"
    /-- The number is the highest number among the IDs of the area that are declared or withdrawn, plus one. Gaps between numbers are not filled. -/
    criterion highest_plus_one formalized
    /-- If no ID of the area is declared or withdrawn, the number is `001`. -/
    criterion first_is_001 formalized
    /-- The number is padded with leading zeros to three digits; the number after `999` is `1000`. -/
    criterion three_digits formalized
    /-- The ID is the prefix of the area, an underscore and the number, so that IDs with different numbers differ. -/
    criterion id_form formalized
    /-- If `<AREA>` is not declared in the modules that it reads, `kukw next-id` shows no ID. -/
    criterion declared_area_only formalized
    /-- In that case, it prints an error on standard error and exits with status 1. -/
    criterion undeclared_area_error tested "the output and the exit status are at the boundary of the model"
    /-- If `formalDir` is not set and the working directory has no formal base in `formal/`, such as in `formal/` itself, `kukw next-id` prints on standard error that it is run at the root of the project, prints nothing on standard output, and exits with status 1. -/
    criterion run_at_root tested "the working directory is at the boundary of the model"
    /-- If a module that `kukw next-id` reads, the root module `Requirements` or a module that it imports, has no build in the directory of the formal base, such as before the first `lake build`, `kukw next-id` prints on standard error only that the formal base is not built and that it is built with `lake build` in its directory, prints nothing on standard output, and exits with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the model"
    /-- If a module that it reads was last built with another Lean version than `kukw`, it prints on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, prints nothing on standard output, and exits with status 1. -/
    criterion lean_version tested "the output and the exit status are at the boundary of the model"

/--
Kukw shall let a clarified requirement be withdrawn: its content is removed, and
its ID stays recorded in the module of its area, so that the ID is never
declared again as long as the withdrawal is not removed.
-/
requirement REQ_002 where
  title := "Withdraw a requirement and keep its ID"
  formalLevel := .proved
  acceptance
    /-- A requirement is withdrawn by replacing its declaration with a withdrawal of the same ID in the module of its area; a withdrawal in another module is an error. -/
    criterion replaces_declaration formalized
    /-- The doc comment of the withdrawal gives the reason; a withdrawal without a reason is an error. -/
    criterion reason_required tested "doc comments are read by Lean, outside the model"
    /-- Declaring a requirement whose ID is withdrawn is an error, also in another module. Withdrawing an ID that is already withdrawn is an error. An ID cannot be both declared and withdrawn. -/
    criterion never_redeclared formalized
    /-- A withdrawal names an ID of a declared area. -/
    criterion declared_area formalized
    /-- The ID of a withdrawal has the same form as the ID of a requirement. -/
    criterion id_form tested "the text of names is parsed by Lean, outside the model"
    /-- A trace link to a withdrawn requirement with `formalizes` is an error. -/
    criterion no_link_to_withdrawn formalized
    /-- Withdrawn IDs count when the next ID of an area is computed. -/
    criterion withdrawn_counted formalized

/--
Kukw shall let each acceptance criterion of a requirement be declared with a
name, and, when the decided formal level is "specified" or higher, with a mark
that says whether it is formalized or tested, so that links can name a single
criterion.
-/
requirement REQ_003 where
  title := "Declare acceptance criteria with names and marks"
  formalLevel := .none
  acceptance
    /-- A criterion is declared in the `acceptance` section of `requirement`, with a doc comment that states it and a name, and becomes the declaration `<ID>.<name>`. A criterion without a statement is an error. -/
    criterion declared
    /-- Two criteria of one requirement with the same name are an error. -/
    criterion unique_name
    /-- When the decided formal level is "specified" or higher, each criterion is marked `formalized` or `tested "<reason>"`; a missing mark or an empty reason is an error. When it is "none", a mark is an error. -/
    criterion marked
    /-- The `kukw` command can read the criteria of each requirement, with their names and marks, from the built environment. -/
    criterion readable
