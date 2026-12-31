module

public import Kukw.Requirement
public import Requirements.Glossary

/-!
# Requirements: management of requirements

The requirements on how Kukw declares requirement areas, declares and identifies
requirements, withdraws their IDs, and declares their acceptance criteria and
the terms that they use.
-/

/-- The management of requirements: how they, their areas, their acceptance criteria and the terms that these use are declared, how requirements are identified, and how their IDs are withdrawn. -/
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
      when "`kukw next-id <AREA>` is run at the root of a project, for an {area} `<AREA>` declared in the {requirement_modules}"
      shall "{show_next_id}, which is the ID that `requirement` accepts as the ID of a requirement of the {area} `<AREA>` with the number one more than the highest number among the IDs of the {area} that are {used_id} in the {requirement_modules}, or with the number 1 if there is none, without filling gaps between numbers"
    /-- The ID that `kukw next-id` shows is never one that is already declared or withdrawn in the requirements that it reads. -/
    criterion fresh proved
      when "`kukw next-id <AREA>` is run at the root of a project, for an {area} `<AREA>` declared in the {requirement_modules}"
      shall "{show_next_id}, which is not {used_id} in the {requirement_modules}"
    /-- For an area declared in the requirements that it reads, `kukw next-id` prints only the ID, as one line on standard output, and exits with status 0. -/
    criterion prints_id tested
      when "`kukw next-id <AREA>` is run at the root of a project, for an {area} `<AREA>` declared in the {requirement_modules}"
      shall "print the ID, and nothing else, as one line on standard output, and exit with status 0"
    /-- `kukw next-id` reads only the requirements of the formal base, so that the specs need no build. -/
    criterion reads_requirements tested
      when "`kukw next-id <AREA>` is run at the root of a project"
      shall "read the {requirement_modules}, and no other module"
    /-- `kukw next-id` shows no ID for an area that the requirements it reads do not declare. -/
    criterion undeclared_no_id proved
      if "`kukw next-id <AREA>` is run and `<AREA>` is not an {area} that is declared in the {requirement_modules}"
      shall "not {show_next_id}"
    /-- For an area that the requirements it reads do not declare, `kukw next-id` prints an error, prints nothing on standard output, and exits with status 1. -/
    criterion undeclared_error tested
      if "`kukw next-id <AREA>` is run and `<AREA>` is not an {area} that is declared in the {requirement_modules}"
      shall "print an error on standard error, print nothing on standard output, and exit with status 1"

/--
Kukw shall let an ID be withdrawn, such as that of a requirement that is no
longer wanted: the requirement is removed, and its ID stays recorded in the
module of its area, so that no requirement is declared with it again as long as
the withdrawal is not removed.
-/
requirement REQ_002 where
  title := "Withdraw an ID and keep it recorded"
  acceptance
    /-- An ID is withdrawn with `withdrawn_id <ID>`, written in the module of its area, in place of the requirement with this ID if there is one, with the reason in its doc comment. -/
    criterion accepts_withdrawal tested
      shall "accept as the withdrawal of an {requirement_id} `withdrawn_id` followed by the {requirement_id}, with a doc comment that gives the reason, written in the module that declares its {area}, in place of the declaration of the requirement with this ID if there is one"
    /-- A withdrawal outside the module that declares the area of its ID is an error. -/
    criterion in_area_module proved
      if "a withdrawal is written in a module other than the one that declares the {area} of its ID"
      shall "report an error"
    /-- A withdrawal without a reason in its doc comment is an error. -/
    criterion reason_required tested
      if "a withdrawal has no doc comment, or one that is {blank}"
      shall "report an error"
    /-- A withdrawal of an ID whose area is not declared is an error. -/
    criterion declared_area proved
      if "a withdrawal names an ID whose {area} is not declared"
      shall "report an error"
    /-- As long as no withdrawal is removed, and a requirement leaves its module only when its ID is withdrawn, an ID that is declared or withdrawn is never declared again, in any module. -/
    criterion never_redeclared proved
      while "no withdrawal has been removed, and the ID of every requirement that left its module was withdrawn"
      if "a requirement is declared with an ID that is {used_id}, in the same module or in another one"
      shall "report an error"
    /-- Withdrawing an ID that is already withdrawn is an error. -/
    criterion withdrawn_once proved
      if "an ID that is {withdrawn} is withdrawn again"
      shall "report an error"
    /-- Withdrawing an ID whose requirement is still declared, in the same module or in one that it imports, is an error. -/
    criterion not_declared proved
      if "a withdrawal names an ID with which a requirement is declared in its module or in a module that its module imports"
      shall "report an error"
    /-- A `formalizes` link that names a withdrawn ID, alone or with the name of a criterion, is an error. -/
    criterion no_link_to_withdrawn proved
      if "`formalizes` names an ID that is {withdrawn}, alone or followed by the name of a criterion"
      shall "report an error"

/--
Kukw shall let a requirement be declared with its statement, and each
of its acceptance criteria with a statement and a name, so that links can name
a single criterion.
-/
requirement REQ_003 where
  title := "Declare a requirement with its statement and acceptance criteria"
  acceptance
    /-- A requirement is declared with its statement in the doc comment, its ID, a title, and one or more acceptance criteria, in this order. -/
    criterion accepts_requirement tested
      shall "accept as the declaration of a requirement a doc comment that is not {blank}, as its statement, `requirement`, an {requirement_id}, `where`, `title :=` with a string, and `acceptance` with one or more criteria, in this order"
    /-- A declaration of a requirement without a statement, a title or a criterion, or with its parts repeated, in another order or with others among them, is an error. -/
    criterion rejects_other_requirement tested
      if "the declaration of a requirement has no doc comment or one that is {blank}, no title, no `acceptance` or no criterion in it, or has a part twice, in another order, or one that `requirement` does not know"
      shall "report an error"
    /-- A criterion is written in the `acceptance` section with a doc comment that states it, and a name after `criterion` that is one identifier, without `«»`, and not a field of a requirement. -/
    criterion accepts_criterion tested
      shall "accept as the statement of a criterion, in the `acceptance` section of `requirement`, a doc comment that is not {blank}, and as its name, after the keyword `criterion`, one identifier, without dots and `«»`, other than the name of a field of a requirement"
    /-- A criterion without a statement, or whose name has several components, is written with `«»`, as Lean asks for characters that it does not take in an identifier, or is a field of a requirement, is an error. -/
    criterion rejects_other_criterion tested
      if "the declaration of a criterion has no doc comment or one that is {blank}, or a name of several components, a name with `«»`, or the name of a field of a requirement"
      shall "report an error"
    /-- A criterion `<name>` of the requirement `<ID>` is declared as `<ID>.<name>`. -/
    criterion declared_as tested
      when "a requirement `<ID>` is declared with a criterion named `<name>`"
      shall "declare the criterion as `<ID>.<name>`"
    /-- Two criteria of one requirement with the same name are an error. -/
    criterion unique_name tested
      if "a requirement is declared with two criteria of the same name"
      shall "report an error"
    /-- The `kukw` command can read the criteria of each requirement, with their names, from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment each {acceptance_criterion} of every {declared_requirement}, with its name"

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
      shall "accept as the declaration of an {area} `requirement_area` followed by a prefix that it accepts as the {area_prefix}, with a doc comment that describes the {area}"
    /-- An area without a description in its doc comment is an error. -/
    criterion no_description tested
      if "the declaration of an {area} has no doc comment, or one that is {blank}"
      shall "report an error"
    /-- The prefix of an area is an upper-case letter from `A` to `Z`, followed by such letters and digits, such as `CORE`. -/
    criterion accepts_prefix proved
      shall "accept as the {area_prefix} an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`, such as `CORE`"
    /-- A text that is given as the prefix of an area and is not an upper-case letter followed by upper-case letters and digits, such as `Core` or `CO_RE`, is an error. -/
    criterion rejects_other_prefix proved
      if "the text that is given as the {area_prefix} is not an upper-case letter from `A` to `Z` followed by such letters and the digits `0` to `9`"
      shall "report an error"
    /-- Declaring an area twice is an error, also in two different modules. -/
    criterion declared_once proved
      if "an {area} is declared that is already declared, in the same module or in another one"
      shall "report an error"
    /-- What a requirement is declared with, or a withdrawal names, as an ID is the prefix of its area, an underscore and a number from 1, padded with zeros to three digits, such as `CORE_001` or `CORE_1000`. -/
    criterion accepts_id proved
      shall "accept as the ID in the declaration of a requirement or in a withdrawal a prefix that it accepts as the {area_prefix}, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`"
    /-- A text of another form in the place of the ID, such as `CORE_01`, `CORE_0001` or `CORE_000`, is an error, so that an area and a number have only one ID. -/
    criterion rejects_other_id proved
      if "the declaration of a requirement or a withdrawal has in the place of the ID a text that is not a prefix that it accepts as the {area_prefix}, an underscore, and a number from 1 in decimal, padded with leading zeros to three digits, such as `CORE_0001`, `CORE_01` or `CORE_000`"
      shall "report an error"
    /-- The error for a text of another form in the place of a prefix or an ID says which form it must have, with an example. -/
    criterion form_message tested
      if "the text in the place of the {area_prefix} in the declaration of an {area}, or of the {requirement_id} in the declaration of a requirement or in a withdrawal, does not have the form that it accepts"
      shall "say in the error which form it accepts, with an example, such as `CORE` or `CORE_001`"
    /-- A requirement whose area is not declared in its module or in a module that it imports is an error. -/
    criterion declared_area proved
      if "a requirement is declared with an ID whose {area} is not declared in its module or in a module that its module imports"
      shall "report an error"
    /-- Specs and the `kukw` command can read the declared areas, with their descriptions, from the built environment. -/
    criterion readable tested
      shall "let specs and the `kukw` command read from the built environment each declared {area}, with its description"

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
      shall "accept as the {ears_pattern} of a criterion, after its name and its {verification_level}, the keywords `where`, `while`, `when` or `if`, and `shall`, in this order, each followed by a string that is not {blank}, in any language, which may refer to terms as `REQ_007` states, where every keyword but `shall` may be left out and `when` and `if` are not both given"
    /-- A pattern without `shall`, with both `when` and `if`, with a keyword repeated or out of order, or with an empty slot is an error. -/
    criterion rejects_other_pattern tested
      if "the {ears_pattern} of a criterion has no `shall`, has both `when` and `if`, has a keyword twice or its keywords in another order, or has a slot whose string is {blank}"
      shall "report an error"
    /-- The `kukw` command can read the slots of each criterion, with their keywords, from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment the slots of each criterion, each with its keyword, beside its name and its {verification_level}"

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
      shall "accept as the {verification_level} of a criterion, right after its name, one of `untested`, `tested`, `modelChecked` and `proved`"
    /-- A criterion without a level, with another word in its place, or with a string after its level is an error. -/
    criterion rejects_other_level tested
      if "the declaration of a criterion gives no {verification_level} after its name, gives another word there, or gives a string after its level"
      shall "report an error"
    /-- The `kukw` command can read the verification level of each criterion from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment the {verification_level} of each criterion, beside its name"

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
    /-- A text of another form in the place of the reference name, such as `REQ_001` or `a.b`, is an error. -/
    criterion rejects_other_name proved
      if "the text in the place of the reference name in the declaration of a term is not one identifier, without dots and `«»`, or has the form of the ID of a requirement, such as `a.b` or `REQ_001`"
      shall "report an error"
    /-- A declaration of a term outside the module `Requirements.Glossary` is an error. -/
    criterion in_glossary proved
      if "the declaration of a {term} is written in a module other than `Requirements.Glossary`"
      shall "report an error"
    /-- Declaring a term twice is an error. -/
    criterion declared_once proved
      if "a {term} is declared with a reference name that is already declared"
      shall "report an error"
    /-- In a slot of a criterion and in the definition of a term, `{<name>}` refers to a term, and `\{` is the character `{`. -/
    criterion accepts_reference tested
      shall "accept, in the slots of a criterion and in the definition of a term, `\{<name>}` as a reference to the term with the reference name `<name>`, and `\\\{` as the character `\{`"
    /-- A `{` that starts no reference is an error, unless it is written `\{`. -/
    criterion rejects_other_reference tested
      if "a `\{` in a slot of a criterion or in the definition of a term is not written `\\\{`, and is not followed by a reference name and `}`"
      shall "report an error"
    /-- A reference with a name that no term declared before it has is an error. -/
    criterion unresolved proved
      if "a reference names no {term} that is declared before it, in its module or in a module that its module imports"
      shall "report an error"
    /-- The `kukw` command can read the terms, and which terms each slot and each definition refer to, from the built environment. -/
    criterion readable tested
      shall "let the `kukw` command read from the built environment each {term}, with its display name and its definition, and the terms that each slot of a criterion and each definition refer to"
