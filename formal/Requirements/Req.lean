module

public import Kukw.Requirement
public import Requirements.Glossary

/-!
# Requirements: management of requirements

The requirements on how Kukw declares requirement areas, declares, identifies
and withdraws requirements, and declares their acceptance criteria and the terms
that they use.
-/

/-- The management of requirements: how they, their areas, their acceptance criteria and the terms that these use are declared, and how requirements are identified and withdrawn. -/
requirement_area REQ

/--
Kukw shall show the ID to give to the next requirement of a declared requirement
area: the prefix of the area, an underscore, and the number after the highest
number used in the area so far, counting the IDs that were withdrawn.
-/
requirement REQ_001 where
  title := "Show the next ID of an area"
  acceptance
    /-- For an area declared in the requirements that it reads, `kukw next-id` shows the ID after the highest number used in the area, counting withdrawn IDs and leaving gaps unfilled, or the ID numbered `001`, such as `CORE_001`, for an area that has none. -/
    criterion shows_next proved
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show the ID that `requirement` accepts as the ID of a requirement of the area `<AREA>` with the number one more than the highest number among the IDs of the area that are declared or withdrawn in the root module `Requirements` or in a module that it imports, or with the number 1 if there is none, without filling gaps between numbers"
    /-- The ID that `kukw next-id` shows is never one that is already declared or withdrawn in the requirements that it reads. -/
    criterion fresh proved
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show an ID that is not declared or withdrawn in the root module `Requirements` or in a module that it imports"
    /-- For an area declared in the requirements that it reads, `kukw next-id` prints only the ID, as one line on standard output, and exits with status 0. -/
    criterion prints_id tested
      when "`kukw next-id <AREA>` is run at the root of a project, for an area `<AREA>` declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "print the ID, and nothing else, as one line on standard output, and exit with status 0"
    /-- `kukw next-id` reads the formal base as it was last built, without building it. -/
    criterion reads_last_build tested
      when "`kukw next-id <AREA>` is run"
      shall "read the formal base as it was last built, and not build it"
    /-- `kukw next-id` shows no ID for an area that the requirements it reads do not declare. -/
    criterion undeclared_no_id proved
      if "`kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "show no ID"
    /-- For an area that the requirements it reads do not declare, `kukw next-id` prints an error, prints nothing on standard output, and exits with status 1. -/
    criterion undeclared_error tested
      if "`kukw next-id <AREA>` is run and `<AREA>` is not declared in the root module `Requirements` of the formal base or in a module that it imports"
      shall "print an error on standard error, print nothing on standard output, and exit with status 1"
    /-- Run where `formalDir` is not set and there is no formal base in `formal/`, such as in `formal/` itself, `kukw next-id` says that it is to be run at the root of the project, and exits with status 1. -/
    criterion run_at_root tested
      if "`kukw next-id <AREA>` is run where `formalDir` is not set and the working directory has no formal base in `formal/`, such as in `formal/` itself"
      shall "print on standard error that it is to be run at the root of the project, print nothing on standard output, and exit with status 1"
    /-- Before the formal base is built, `kukw next-id` says only that it is not built and that `lake build` in its directory builds it, and exits with status 1. -/
    criterion not_built tested
      if "`kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If the formal base was last built with another Lean version than `kukw`, `kukw next-id` names both versions, says that they must match, and exits with status 1. -/
    criterion lean_version tested
      if "`kukw next-id <AREA>` is run and the root module `Requirements` of the formal base or a module that it imports was last built with another Lean version than `kukw`"
      shall "print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1"

/--
Kukw shall let a clarified requirement be withdrawn: its content is removed, and
its ID stays recorded in the module of its area, so that the ID is never
declared again as long as the withdrawal is not removed.
-/
requirement REQ_002 where
  title := "Withdraw a requirement and keep its ID"
  acceptance
    /-- A requirement is withdrawn with `withdrawn_requirement <ID>`, written in place of its declaration in the module of its area, with the reason in its doc comment. -/
    criterion accepts_withdrawal tested
      shall "accept as the withdrawal of a requirement `withdrawn_requirement` followed by its ID, with a doc comment that gives the reason, written in place of the declaration of the requirement in the module that declares its area"
    /-- A withdrawal outside the module that declares the area of its ID is an error. -/
    criterion in_area_module proved
      if "a withdrawal is written in a module other than the one that declares the area of its ID"
      shall "report an error"
    /-- A withdrawal without a reason in its doc comment is an error. -/
    criterion reason_required tested
      if "a withdrawal has no doc comment, or one that is {blank}"
      shall "report an error"
    /-- A withdrawal of an ID whose area is not declared is an error. -/
    criterion declared_area proved
      if "a withdrawal names an ID whose area is not declared"
      shall "report an error"
    /-- As long as no withdrawal is removed, and requirements leave their module only by being withdrawn, an ID that is declared or withdrawn is never declared again, in any module. -/
    criterion never_redeclared proved
      while "no withdrawal has been removed, and every requirement that left the module of its area was withdrawn"
      if "a requirement is declared with an ID that is declared or withdrawn, in the same module or in another one"
      shall "report an error"
    /-- Withdrawing an ID that is already withdrawn is an error. -/
    criterion withdrawn_once proved
      if "an ID that is withdrawn is withdrawn again"
      shall "report an error"
    /-- Withdrawing an ID whose requirement is still declared, in the same module or in one that it imports, is an error. -/
    criterion not_declared proved
      if "a withdrawal names an ID that is declared as a requirement in its module or in a module that its module imports"
      shall "report an error"
    /-- A `formalizes` link to a withdrawn requirement, or to one of its criteria, is an error. -/
    criterion no_link_to_withdrawn proved
      if "`formalizes` names a withdrawn requirement or a criterion of it"
      shall "report an error"

/--
Kukw shall let a clarified requirement be declared with its statement, and each
of its acceptance criteria with a statement and a name, so that links can name
a single criterion.
-/
requirement REQ_003 where
  title := "Declare a requirement with its statement and acceptance criteria"
  acceptance
    /-- A requirement without a statement in its doc comment is an error. -/
    criterion rejects_no_statement tested
      if "a requirement has no doc comment, or one that is {blank}"
      shall "report an error"
    /-- A criterion is written in the `acceptance` section with a doc comment that states it, and a name after `criterion` that is one identifier and not a field of a requirement. -/
    criterion accepts_criterion tested
      shall "accept as the statement of a criterion, in the `acceptance` section of `requirement`, a doc comment that is not {blank}, and as its name, after the keyword `criterion`, one identifier other than the name of a field of a requirement"
    /-- A criterion without a statement, or whose name has several components or is a field of a requirement, is an error. -/
    criterion rejects_other_criterion tested
      if "a criterion has no doc comment or one that is {blank}, or a name of several components or the name of a field of a requirement"
      shall "report an error"
    /-- A criterion `<name>` of the requirement `<ID>` is declared as `<ID>.<name>`. -/
    criterion declared_as tested
      when "a requirement `<ID>` is declared with a criterion named `<name>`"
      shall "declare the criterion as `<ID>.<name>`"
    /-- Two criteria of one requirement with the same name are an error. -/
    criterion unique_name tested
      if "two criteria of one requirement have the same name"
      shall "report an error"
    /-- The `kukw` command can read the criteria of each requirement, with their names, from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment the criteria of each requirement, with their names"

/--
Kukw shall let a project declare its requirement areas, each once, with a prefix
and a description. As the ID of a requirement, it shall accept only the prefix
of a declared area, an underscore and a number, written in one form, so that an
ID names one area and one number, and an area and a number have one ID.
-/
requirement REQ_004 where
  title := "Declare requirement areas and the form of IDs"
  acceptance
    /-- An area is declared with `requirement_area <PREFIX>` and a doc comment that describes it. -/
    criterion accepts_area tested
      shall "accept as the declaration of an area `requirement_area` followed by a prefix that it accepts as the prefix of an area, with a doc comment that describes the area"
    /-- An area without a description in its doc comment is an error. -/
    criterion no_description tested
      if "the declaration of an area has no doc comment, or one that is {blank}"
      shall "report an error"
    /-- The prefix of an area is an upper-case letter from `A` to `Z`, followed by such letters and digits, such as `CORE`. -/
    criterion accepts_prefix proved
      shall "accept as the prefix of an area an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`, such as `CORE`"
    /-- A prefix of an area that is not an upper-case letter followed by upper-case letters and digits, such as `Core` or `CO_RE`, is an error. -/
    criterion rejects_other_prefix proved
      if "the prefix of an area is not an upper-case letter from `A` to `Z` followed by such letters and the digits `0` to `9`"
      shall "report an error"
    /-- Declaring an area twice is an error, also in two different modules. -/
    criterion declared_once proved
      if "an area is declared that is already declared, in the same module or in another one"
      shall "report an error"
    /-- The ID of a requirement or a withdrawal is the prefix of its area, an underscore and a number from 1, padded with zeros to three digits, such as `CORE_001` or `CORE_1000`. -/
    criterion accepts_id proved
      shall "accept as the ID of a requirement or of a withdrawal a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`"
    /-- An ID of another form, such as `CORE_01`, `CORE_0001` or `CORE_000`, is an error, so that an area and a number have only one ID. -/
    criterion rejects_other_id proved
      if "the ID of a requirement or of a withdrawal is not a prefix that it accepts as the prefix of an area, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_0001`, `CORE_01` or `CORE_000`"
      shall "report an error"
    /-- A requirement whose area is not declared in its module or in a module that it imports is an error. -/
    criterion declared_area proved
      if "a requirement names an ID whose area is not declared in its module or in a module that its module imports"
      shall "report an error"
    /-- Specs and the `kukw` command can read the declared areas, with their descriptions, from the built environment. -/
    criterion readable tested
      shall "let specs and the `kukw` command read from the built environment the declared areas, with their descriptions"

/--
Kukw shall accept an acceptance criterion of a requirement only when it gives
one of the patterns of EARS, with fixed keywords and a string for each slot, so
that every criterion states its condition and its response in places of their
own.
-/
requirement REQ_005 where
  title := "Write acceptance criteria in EARS"
  acceptance
    /-- Every criterion gives a pattern of EARS after its name and its verification level: `where`, `while`, `when` or `if`, and `shall`, in this order, each with the text of its slot in any language, which may refer to terms of the glossary. Only `shall` is required. -/
    criterion accepts_pattern tested
      shall "accept as the pattern of a criterion, after its name and its verification level, the keywords `where`, `while`, `when` or `if`, and `shall`, in this order, each followed by a string that is not {blank}, in any language, which may refer to terms as `REQ_007` states, where every keyword but `shall` may be left out and `when` and `if` are not both given"
    /-- A pattern without `shall`, with both `when` and `if`, with a keyword repeated or out of order, or with an empty slot is an error. -/
    criterion rejects_other_pattern tested
      if "the pattern of a criterion has no `shall`, has both `when` and `if`, has a keyword twice or its keywords in another order, or has a slot whose string is {blank}"
      shall "report an error"
    /-- The `kukw` command can read the slots of each criterion, with their keywords, from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment the slots of each criterion, each with its keyword, beside its name and its verification level"

/--
Kukw shall accept, for each acceptance criterion of a requirement, the
verification level decided for it during clarification, and no level for the
requirement itself, so that the strength of each guarantee is stated where it
is checked.
-/
requirement REQ_006 where
  title := "Decide the verification level of each acceptance criterion"
  acceptance
    /-- Each criterion gives its verification level right after its name: `untested`, `tested`, `modelChecked` or `proved`. -/
    criterion accepts_level tested
      shall "accept as the verification level of a criterion, right after its name, one of `untested`, `tested`, `modelChecked` and `proved`"
    /-- A criterion without a level, with another word in its place, or with a string after its level is an error. -/
    criterion rejects_other_level tested
      if "a criterion gives no verification level after its name, gives another word there, or gives a string after its level"
      shall "report an error"
    /-- The `kukw` command can read the verification level of each criterion from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment the verification level of each criterion, beside its name"

/--
Kukw shall let a project define the terms of its requirements in a glossary of
its formal base, each once, and let acceptance criteria and definitions refer to
them, so that a term means the same wherever it is used.
-/
requirement REQ_007 where
  title := "Define the terms of requirements in a glossary"
  acceptance
    /-- A term is declared with `glossary_term <name> where`, optionally a display name after `display :=`, and its definition after `definition :=`. -/
    criterion accepts_term tested
      shall "accept as the declaration of a term `glossary_term`, a reference name that it accepts as the reference name of a term, `where`, optionally `display :=` with a string that is not {blank}, and `definition :=` with a string that is not {blank}"
    /-- A term without a definition, or whose definition or display name is empty or blank, is an error. -/
    criterion rejects_other_term tested
      if "the declaration of a term has no definition, or a definition or a display name that is {blank}"
      shall "report an error"
    /-- The reference name of a term is one identifier that does not look like the ID of a requirement, such as `plain_path`. -/
    criterion accepts_name proved
      shall "accept as the reference name of a term one identifier, without dots and `«»`, that does not have the form of the ID of a requirement, such as `plain_path`"
    /-- A reference name of another form, such as `REQ_001` or `a.b`, is an error. -/
    criterion rejects_other_name proved
      if "the reference name of a term is not one identifier, without dots and `«»`, or has the form of the ID of a requirement, such as `a.b` or `REQ_001`"
      shall "report an error"
    /-- A term declared outside the module `Requirements.Glossary` is an error. -/
    criterion in_glossary proved
      if "a term is declared in a module other than `Requirements.Glossary`"
      shall "report an error"
    /-- Declaring a term twice is an error. -/
    criterion declared_once proved
      if "a term is declared with a reference name that is already declared"
      shall "report an error"
    /-- In a slot of a criterion and in the definition of a term, `{<name>}` refers to a term, and `\{` is the character `{`. -/
    criterion accepts_reference tested
      shall "accept, in the slots of a criterion and in the definition of a term, `\{<name>}` as a reference to the term with the reference name `<name>`, and `\\\{` as the character `\{`"
    /-- A `{` that starts no reference is an error, unless it is written `\{`. -/
    criterion rejects_other_reference tested
      if "a `\{` in a slot of a criterion or in the definition of a term is not written `\\\{`, and is not followed by a reference name and `}`"
      shall "report an error"
    /-- A reference to a term that is not declared before it is an error. -/
    criterion unresolved proved
      if "a reference names a term that is not declared before it, in its module or in a module that its module imports"
      shall "report an error"
    /-- The `kukw` command can read the terms, and which terms each slot and each definition refer to, from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment each term, with its display name and its definition, and the terms that each slot of a criterion and each definition refer to"
