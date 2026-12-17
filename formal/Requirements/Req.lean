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
    /-- For an area declared in the requirements that it reads, `kukw next-id` shows the ID after the highest number used in the area, counting withdrawn IDs and leaving gaps unfilled, or the ID numbered `001`, such as `CORE_001`, for an area that has none. -/
    criterion shows_next formalized
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show the ID that `requirement` accepts as the ID of a requirement of the area `<AREA>` with the number one more than the highest number among the IDs of the area that are declared or withdrawn in the root module `Requirements` or in a module that it imports, or with the number 1 if there is none, without filling gaps between numbers"
    /-- The ID that `kukw next-id` shows is never one that is already declared or withdrawn in the requirements that it reads. -/
    criterion fresh formalized
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show an ID that is not declared or withdrawn in the root module `Requirements` or in a module that it imports"
    /-- For an area declared in the requirements that it reads, `kukw next-id` prints only the ID, as one line on standard output, and exits with status 0. -/
    criterion prints_id tested "the output and the exit status are at the boundary of the model"
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "print the ID, and nothing else, as one line on standard output, and exit with status 0"
    /-- `kukw next-id` reads the formal base as it was last built, without building it. -/
    criterion reads_last_build tested "when it reads the build is at the boundary of the model"
      when "`kukw next-id <AREA>` is run"
      shall "read the formal base as it was last built, and not build it"
    /-- `kukw next-id` shows no ID for an area that the requirements it reads do not declare. -/
    criterion undeclared_no_id formalized
      if "`kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show no ID"
    /-- For an area that the requirements it reads do not declare, `kukw next-id` prints an error, prints nothing on standard output, and exits with status 1. -/
    criterion undeclared_error tested "the output and the exit status are at the boundary of the model"
      if "`kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "print an error on standard error, print nothing on standard output, and exit with status 1"
    /-- Run where `formalDir` is not set and there is no formal base in `formal/`, such as in `formal/` itself, `kukw next-id` says that it is to be run at the root of the project, and exits with status 1. -/
    criterion run_at_root tested "the working directory is at the boundary of the model"
      if "`kukw next-id <AREA>` is run where `formalDir` is not set and the working directory has no formal base in `formal/`, such as in `formal/` itself"
      shall "print on standard error that it is to be run at the root of the project, print nothing on standard output, and exit with status 1"
    /-- Before the formal base is built, `kukw next-id` says only that it is not built and that `lake build` in its directory builds it, and exits with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the model"
      if "`kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If the formal base was last built with another Lean version than `kukw`, `kukw next-id` names both versions, says that they must match, and exits with status 1. -/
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
    /-- A requirement is withdrawn with `withdrawn_requirement <ID>`, written in place of its declaration in the module of its area, with the reason in its doc comment. -/
    criterion accepts_withdrawal tested "the syntax and doc comments are read by Lean, outside the model"
      shall "accept as the withdrawal of a requirement `withdrawn_requirement` followed by its ID, with a doc comment that gives the reason, written in place of the declaration of the requirement in the module that declares its area"
    /-- A withdrawal outside the module that declares the area of its ID is an error. -/
    criterion in_area_module formalized
      if "a withdrawal is written in a module other than the one that declares the area of its ID"
      shall "report an error"
    /-- A withdrawal without a reason in its doc comment is an error. -/
    criterion reason_required tested "doc comments are read by Lean, outside the model"
      if "a withdrawal has no doc comment, or one that is empty or blank"
      shall "report an error"
    /-- A withdrawal of an ID whose area is not declared is an error. -/
    criterion declared_area formalized
      if "a withdrawal names an ID whose area is not declared"
      shall "report an error"
    /-- As long as no withdrawal is removed, and requirements leave their module only by being withdrawn, an ID that is declared or withdrawn is never declared again, in any module. -/
    criterion never_redeclared formalized
      while "no withdrawal has been removed, and every requirement that left the module of its area was withdrawn"
      if "a requirement is declared with an ID that is declared or withdrawn, in the same module or in another one"
      shall "report an error"
    /-- Withdrawing an ID that is already withdrawn is an error. -/
    criterion withdrawn_once formalized
      if "an ID that is withdrawn is withdrawn again"
      shall "report an error"
    /-- Withdrawing an ID whose requirement is still declared, in the same module or in one that it imports, is an error. -/
    criterion not_declared formalized
      if "a withdrawal names an ID that is declared as a requirement in its module or in a module that its module imports"
      shall "report an error"
    /-- A `formalizes` link to a withdrawn requirement, or to one of its criteria, is an error. -/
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
    /-- A requirement without a statement in its doc comment is an error. -/
    criterion rejects_no_statement
      if "a requirement has no doc comment, or one that is empty or blank"
      shall "report an error"
    /-- A criterion is written in the `acceptance` section with a doc comment that states it, and a name after `criterion` that is one identifier and not a field of a requirement. -/
    criterion accepts_criterion
      shall "accept as the statement of a criterion, in the `acceptance` section of `requirement`, a doc comment that is not blank, and as its name, after the keyword `criterion`, one identifier other than the name of a field of a requirement"
    /-- A criterion without a statement, or whose name has several components or is a field of a requirement, is an error. -/
    criterion rejects_other_criterion
      if "a criterion has no doc comment or one that is empty or blank, or a name of several components or the name of a field of a requirement"
      shall "report an error"
    /-- A criterion `<name>` of the requirement `<ID>` is declared as `<ID>.<name>`. -/
    criterion declared_as
      when "a requirement `<ID>` is declared with a criterion named `<name>`"
      shall "declare the criterion as `<ID>.<name>`"
    /-- Two criteria of one requirement with the same name are an error. -/
    criterion unique_name
      if "two criteria of one requirement have the same name"
      shall "report an error"
    /-- When the decided formal level is "specified" or higher, each criterion is marked `formalized`, or `tested` with the reason why it is not formalized. -/
    criterion accepts_mark
      while "the decided formal level of a requirement is \"specified\" or higher"
      shall "accept as the mark of a criterion of it `formalized`, or `tested` followed by a string that is not blank, the reason why it is not formalized"
    /-- When the decided formal level is "specified" or higher, a criterion without a mark, or marked `tested` without a reason, is an error. -/
    criterion rejects_missing_mark
      while "the decided formal level of a requirement is \"specified\" or higher"
      if "a criterion of it has no mark, or is marked `tested` with an empty or blank reason"
      shall "report an error"
    /-- When the decided formal level is "none", a criterion has no mark. -/
    criterion accepts_no_mark
      while "the decided formal level of a requirement is \"none\""
      shall "accept a criterion of it without a mark"
    /-- When the decided formal level is "none", a marked criterion is an error. -/
    criterion rejects_mark
      while "the decided formal level of a requirement is \"none\""
      if "a criterion of it has a mark"
      shall "report an error"
    /-- The `kukw` command can read the criteria of each requirement, with their names and marks, from the built environment. -/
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
    /-- An area is declared with `requirement_area <PREFIX>` and a doc comment that describes it. -/
    criterion accepts_area tested "doc comments are read by Lean, outside the model"
      shall "accept as the declaration of an area `requirement_area` followed by a prefix that it accepts as the prefix of an area, with a doc comment that describes the area"
    /-- An area without a description in its doc comment is an error. -/
    criterion no_description tested "doc comments are read by Lean, outside the model"
      if "the declaration of an area has no doc comment, or one that is empty or blank"
      shall "report an error"
    /-- The prefix of an area is an upper-case letter from `A` to `Z`, followed by such letters and digits, such as `CORE`. -/
    criterion accepts_prefix formalized
      shall "accept as the prefix of an area an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`, such as `CORE`"
    /-- A prefix of an area that is not an upper-case letter followed by upper-case letters and digits, such as `Core` or `CO_RE`, is an error. -/
    criterion rejects_other_prefix formalized
      if "the prefix of an area is not an upper-case letter from `A` to `Z` followed by such letters and the digits `0` to `9`"
      shall "report an error"
    /-- Declaring an area twice is an error, also in two different modules. -/
    criterion declared_once formalized
      if "an area is declared that is already declared, in the same module or in another one"
      shall "report an error"
    /-- The ID of a requirement or a withdrawal is the prefix of its area, an underscore and a number from 1, padded with zeros to three digits, such as `CORE_001` or `CORE_1000`. -/
    criterion accepts_id formalized
      shall "accept as the ID of a requirement or of a withdrawal a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`"
    /-- An ID of another form, such as `CORE_01`, `CORE_0001` or `CORE_000`, is an error, so that an area and a number have only one ID. -/
    criterion rejects_other_id formalized
      if "the ID of a requirement or of a withdrawal is not a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_0001`, `CORE_01` or `CORE_000`"
      shall "report an error"
    /-- A requirement whose area is not declared in its module or in a module that it imports is an error. -/
    criterion declared_area formalized
      if "a requirement names an ID whose area is not declared in its module or in a module that its module imports"
      shall "report an error"
    /-- Specs and the `kukw` command can read the declared areas, with their descriptions, from the built environment. -/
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
    /-- Every criterion gives a pattern of EARS after its name and its mark: `where`, `while`, `when` or `if`, and `shall`, in this order, each with the text of its slot in any language. Only `shall` is required. -/
    criterion accepts_pattern
      shall "accept as the pattern of a criterion, after its name and its mark, the keywords `where`, `while`, `when` or `if`, and `shall`, in this order, each followed by a string that is not blank, in any language, where every keyword but `shall` may be left out and `when` and `if` are not both given, whatever the decided formal level of its requirement"
    /-- A pattern without `shall`, with both `when` and `if`, with a keyword repeated or out of order, or with an empty slot is an error. -/
    criterion rejects_other_pattern
      if "the pattern of a criterion has no `shall`, has both `when` and `if`, has a keyword twice or its keywords in another order, or has a slot whose string is empty or blank"
      shall "report an error"
    /-- The `kukw` command can read the slots of each criterion, with their keywords, from the built environment. -/
    criterion readable
      shall "let the `kukw` command read from the built environment the slots of each criterion, each with its keyword, beside its name and its mark"
