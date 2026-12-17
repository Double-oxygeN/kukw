module

public import Kukw.Requirement

/-!
# Requirements: management of requirements

The requirements on how Kukw declares requirement areas, declares, identifies
and withdraws requirements, and declares their acceptance criteria.
-/

/-- The management of requirements: how they, their areas and their acceptance criteria are declared, and how requirements are identified and withdrawn. -/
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
    /-- When `kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports, Kukw shall show the ID that `requirement` accepts as the ID of a requirement of the area `<AREA>` with the number one more than the highest number among the IDs of the area that are declared or withdrawn in the root module `Requirements` or in a module that it imports, or with the number 1 if there is none, without filling gaps between numbers. -/
    criterion shows_next formalized
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show the ID that `requirement` accepts as the ID of a requirement of the area `<AREA>` with the number one more than the highest number among the IDs of the area that are declared or withdrawn in the root module `Requirements` or in a module that it imports, or with the number 1 if there is none, without filling gaps between numbers"
    /-- When `kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports, Kukw shall show an ID that is not declared or withdrawn in the root module `Requirements` or in a module that it imports. -/
    criterion fresh formalized
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show an ID that is not declared or withdrawn in the root module `Requirements` or in a module that it imports"
    /-- When `kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports, Kukw shall print the ID, and nothing else, as one line on standard output, and exit with status 0. -/
    criterion prints_id tested "the output and the exit status are at the boundary of the model"
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "print the ID, and nothing else, as one line on standard output, and exit with status 0"
    /-- When `kukw next-id <AREA>` is run, Kukw shall read the formal base as it was last built, and not build it. -/
    criterion reads_last_build tested "when it reads the build is at the boundary of the model"
      when "`kukw next-id <AREA>` is run"
      shall "read the formal base as it was last built, and not build it"
    /-- If `kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports, Kukw shall show no ID. -/
    criterion undeclared_no_id formalized
      if "`kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show no ID"
    /-- If `kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports, Kukw shall print an error on standard error, print nothing on standard output, and exit with status 1. -/
    criterion undeclared_error tested "the output and the exit status are at the boundary of the model"
      if "`kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "print an error on standard error, print nothing on standard output, and exit with status 1"
    /-- If `kukw next-id <AREA>` is run where `formalDir` is not set and the working directory has no formal base in `formal/`, such as in `formal/` itself, Kukw shall print on standard error that it is run at the root of the project, print nothing on standard output, and exit with status 1. -/
    criterion run_at_root tested "the working directory is at the boundary of the model"
      if "`kukw next-id <AREA>` is run where `formalDir` is not set and the working directory has no formal base in `formal/`, such as in `formal/` itself"
      shall "print on standard error that it is run at the root of the project, print nothing on standard output, and exit with status 1"
    /-- If `kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports has no build in the directory of the formal base, such as before the first `lake build`, Kukw shall print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the model"
      if "`kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If `kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports was last built with another Lean version than `kukw`, Kukw shall print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1. -/
    criterion lean_version tested "the output and the exit status are at the boundary of the model"
      if "`kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports was last built with another Lean version than `kukw`"
      shall "print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1"

/--
Kukw shall let a clarified requirement be withdrawn: its content is removed, and
its ID stays recorded in the module of its area, so that the ID is never
declared again as long as the withdrawal is not removed.
-/
requirement REQ_002 where
  title := "Withdraw a requirement and keep its ID"
  formalLevel := .proved
  acceptance
    /-- Kukw shall accept as the withdrawal of a requirement `withdrawn_requirement` followed by its ID, with a doc comment that gives the reason, written in place of the declaration of the requirement in the module that declares its area. -/
    criterion accepts_withdrawal tested "the syntax and doc comments are read by Lean, outside the model"
      shall "accept as the withdrawal of a requirement `withdrawn_requirement` followed by its ID, with a doc comment that gives the reason, written in place of the declaration of the requirement in the module that declares its area"
    /-- If a withdrawal is written in a module other than the one that declares the area of its ID, Kukw shall report an error. -/
    criterion in_area_module formalized
      if "a withdrawal is written in a module other than the one that declares the area of its ID"
      shall "report an error"
    /-- If a withdrawal has no doc comment, or one that is empty or blank, Kukw shall report an error. -/
    criterion reason_required tested "doc comments are read by Lean, outside the model"
      if "a withdrawal has no doc comment, or one that is empty or blank"
      shall "report an error"
    /-- If a withdrawal names an ID whose area is not declared, Kukw shall report an error. -/
    criterion declared_area formalized
      if "a withdrawal names an ID whose area is not declared"
      shall "report an error"
    /-- While no withdrawal has been removed, and every requirement that left the module of its area was withdrawn, if a requirement is declared with an ID that is declared or withdrawn, in the same module or in another one, Kukw shall report an error. -/
    criterion never_redeclared formalized
      while "no withdrawal has been removed, and every requirement that left the module of its area was withdrawn"
      if "a requirement is declared with an ID that is declared or withdrawn, in the same module or in another one"
      shall "report an error"
    /-- If an ID that is withdrawn is withdrawn again, Kukw shall report an error. -/
    criterion withdrawn_once formalized
      if "an ID that is withdrawn is withdrawn again"
      shall "report an error"
    /-- If a withdrawal names an ID that is declared as a requirement in its module or in a module that its module imports, Kukw shall report an error. -/
    criterion not_declared formalized
      if "a withdrawal names an ID that is declared as a requirement in its module or in a module that its module imports"
      shall "report an error"
    /-- If `formalizes` names a withdrawn requirement or a criterion of it, Kukw shall report an error. -/
    criterion no_link_to_withdrawn formalized
      if "`formalizes` names a withdrawn requirement or a criterion of it"
      shall "report an error"

/--
Kukw shall let a clarified requirement be declared with its statement, and each
of its acceptance criteria with a statement, a name and, when the decided formal
level is "specified" or higher, a mark that says whether it is formalized or
tested, so that links can name a single criterion.
-/
requirement REQ_003 where
  title := "Declare a requirement with its statement and acceptance criteria"
  formalLevel := .none
  acceptance
    /-- If a requirement has no doc comment, or one that is empty or blank, Kukw shall report an error. -/
    criterion rejects_no_statement
      if "a requirement has no doc comment, or one that is empty or blank"
      shall "report an error"
    /-- Kukw shall accept as the statement of a criterion, in the `acceptance` section of `requirement`, a doc comment that is not blank, and as its name, after the keyword `criterion`, one identifier other than the name of a field of a requirement. -/
    criterion accepts_criterion
      shall "accept as the statement of a criterion, in the `acceptance` section of `requirement`, a doc comment that is not blank, and as its name, after the keyword `criterion`, one identifier other than the name of a field of a requirement"
    /-- If a criterion has no doc comment or one that is empty or blank, or a name of several components or the name of a field of a requirement, Kukw shall report an error. -/
    criterion rejects_other_criterion
      if "a criterion has no doc comment or one that is empty or blank, or a name of several components or the name of a field of a requirement"
      shall "report an error"
    /-- When a requirement `<ID>` is declared with a criterion named `<name>`, Kukw shall declare the criterion as `<ID>.<name>`. -/
    criterion declared_as
      when "a requirement `<ID>` is declared with a criterion named `<name>`"
      shall "declare the criterion as `<ID>.<name>`"
    /-- If two criteria of one requirement have the same name, Kukw shall report an error. -/
    criterion unique_name
      if "two criteria of one requirement have the same name"
      shall "report an error"
    /-- While the decided formal level of a requirement is "specified" or higher, Kukw shall accept as the mark of a criterion of it `formalized`, or `tested` followed by a string that is not blank, the reason why it is not formalized. -/
    criterion accepts_mark
      while "the decided formal level of a requirement is \"specified\" or higher"
      shall "accept as the mark of a criterion of it `formalized`, or `tested` followed by a string that is not blank, the reason why it is not formalized"
    /-- While the decided formal level of a requirement is "specified" or higher, if a criterion of it has no mark, or is marked `tested` with an empty or blank reason, Kukw shall report an error. -/
    criterion rejects_missing_mark
      while "the decided formal level of a requirement is \"specified\" or higher"
      if "a criterion of it has no mark, or is marked `tested` with an empty or blank reason"
      shall "report an error"
    /-- While the decided formal level of a requirement is "none", Kukw shall accept a criterion of it without a mark. -/
    criterion accepts_no_mark
      while "the decided formal level of a requirement is \"none\""
      shall "accept a criterion of it without a mark"
    /-- While the decided formal level of a requirement is "none", if a criterion of it has a mark, Kukw shall report an error. -/
    criterion rejects_mark
      while "the decided formal level of a requirement is \"none\""
      if "a criterion of it has a mark"
      shall "report an error"
    /-- Kukw shall let the `kukw` command read from the built environment the criteria of each requirement, with their names and marks. -/
    criterion readable
      shall "let the `kukw` command read from the built environment the criteria of each requirement, with their names and marks"

/--
Kukw shall let a project declare its requirement areas, each once, with a prefix
and a description. As the ID of a requirement, it shall accept only the prefix
of a declared area, an underscore and a number, written in one form, so that an
ID names one area and one number, and an area and a number have one ID.
-/
requirement REQ_004 where
  title := "Declare requirement areas and the form of IDs"
  formalLevel := .proved
  acceptance
    /-- Kukw shall accept as the declaration of an area `requirement_area` followed by a prefix that it accepts as the prefix of an area, with a doc comment that describes the area. -/
    criterion accepts_area tested "doc comments are read by Lean, outside the model"
      shall "accept as the declaration of an area `requirement_area` followed by a prefix that it accepts as the prefix of an area, with a doc comment that describes the area"
    /-- If the declaration of an area has no doc comment, or one that is empty or blank, Kukw shall report an error. -/
    criterion no_description tested "doc comments are read by Lean, outside the model"
      if "the declaration of an area has no doc comment, or one that is empty or blank"
      shall "report an error"
    /-- Kukw shall accept as the prefix of an area an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`, such as `CORE`. -/
    criterion accepts_prefix formalized
      shall "accept as the prefix of an area an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`, such as `CORE`"
    /-- If the prefix of an area is not an upper-case letter from `A` to `Z` followed by such letters and the digits `0` to `9`, Kukw shall report an error. -/
    criterion rejects_other_prefix formalized
      if "the prefix of an area is not an upper-case letter from `A` to `Z` followed by such letters and the digits `0` to `9`"
      shall "report an error"
    /-- If an area is declared that is already declared, in the same module or in another one, Kukw shall report an error. -/
    criterion declared_once formalized
      if "an area is declared that is already declared, in the same module or in another one"
      shall "report an error"
    /-- Kukw shall accept as the ID of a requirement or of a withdrawal a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`. -/
    criterion accepts_id formalized
      shall "accept as the ID of a requirement or of a withdrawal a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`"
    /-- If the ID of a requirement or of a withdrawal is not a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_0001`, `CORE_01` or `CORE_000`, Kukw shall report an error. -/
    criterion rejects_other_id formalized
      if "the ID of a requirement or of a withdrawal is not a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_0001`, `CORE_01` or `CORE_000`"
      shall "report an error"
    /-- If a requirement names an ID whose area is not declared in its module or in a module that its module imports, Kukw shall report an error. -/
    criterion declared_area formalized
      if "a requirement names an ID whose area is not declared in its module or in a module that its module imports"
      shall "report an error"
    /-- Kukw shall let specs and the `kukw` command read from the built environment the declared areas, with their descriptions. -/
    criterion readable tested "the environment is at the boundary of the model"
      shall "let specs and the `kukw` command read from the built environment the declared areas, with their descriptions"

/--
Kukw shall accept an acceptance criterion of a requirement only when it gives
one of the patterns of EARS, with fixed keywords and a string for each slot, so
that every criterion states its condition and its response in places of their
own.
-/
requirement REQ_005 where
  title := "Write acceptance criteria in EARS"
  formalLevel := .none
  acceptance
    /-- Kukw shall accept as the pattern of a criterion, after its name and its mark, the keywords `where`, `while`, `when` or `if`, and `shall`, in this order, each followed by a string that is not blank, in any language, where every keyword but `shall` may be left out and `when` and `if` are not both given, whatever the decided formal level of its requirement. -/
    criterion accepts_pattern
      shall "accept as the pattern of a criterion, after its name and its mark, the keywords `where`, `while`, `when` or `if`, and `shall`, in this order, each followed by a string that is not blank, in any language, where every keyword but `shall` may be left out and `when` and `if` are not both given, whatever the decided formal level of its requirement"
    /-- If the pattern of a criterion has no `shall`, has both `when` and `if`, has a keyword twice or its keywords in another order, or has a slot whose string is empty or blank, Kukw shall report an error. -/
    criterion rejects_other_pattern
      if "the pattern of a criterion has no `shall`, has both `when` and `if`, has a keyword twice or its keywords in another order, or has a slot whose string is empty or blank"
      shall "report an error"
    /-- Kukw shall let the `kukw` command read from the built environment the slots of each criterion, each with its keyword, beside its name and its mark. -/
    criterion readable
      shall "let the `kukw` command read from the built environment the slots of each criterion, each with its keyword, beside its name and its mark"
