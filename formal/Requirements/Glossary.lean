module

public import Kukw.Requirement

/-!
# Requirements: the glossary

The terms of Kukw's own requirements, each defined once. The modules of the
areas import this module, and it imports none of them.
-/

glossary_term blank where
  definition := "empty, or only spaces, tabs and line breaks"

glossary_term plain_path where
  display := "plain path"
  definition := "one or more components separated by `/`, none of which is empty, `.` or `..`"

glossary_term requirement_id where
  display := "ID"
  definition := "a text of the form in which `REQ_004` accepts the ID of a requirement, such as `CORE_001`, also when no requirement has it"

glossary_term declared_requirement where
  display := "requirement"
  definition := "what a project has declared with `requirement`, under an {requirement_id} of its own, that its system must do or satisfy"

glossary_term acceptance_criterion where
  display := "acceptance criterion"
  definition := "one of the statements, each with a name, that a {declared_requirement} is declared with, and that tell whether it is met"

glossary_term term where
  definition := "a word or phrase that the glossary of a project defines, also when no declaration of the specs represents it and no code treats it"

glossary_term formal_base where
  display := "formal base"
  definition := "every {declared_requirement} of a project and its specs, which are built together as a Lean package of their own"

glossary_term formal_base_dir where
  display := "directory of the formal base"
  definition := "the directory of a project in which its {formal_base} is looked for, such as `formal/`"

glossary_term requirement_modules where
  display := "modules of the requirements"
  definition := "the root module `Requirements` of the {formal_base}, and every module that it imports, directly or through other modules"

glossary_term spec_modules where
  display := "modules of the specs"
  definition := "the root module `Specs` of the {formal_base}, and every module that it imports, directly or through other modules, when the {formal_base_dir} has the file `Specs.lean`, and no module otherwise"

glossary_term withdrawn where
  definition := "said of an {requirement_id}: `withdrawn_id` records that no {declared_requirement} is ever declared with it again, whether or not one was"

glossary_term used_id where
  display := "in use"
  definition := "said of an {requirement_id}: a {declared_requirement} is declared with it, or it is {withdrawn}"

glossary_term veil_property where
  display := "property of a Veil model"
  definition := "an `invariant` or a `safety` property of a Veil model"

glossary_term temporal_property where
  display := "temporal property of a Veil model"
  definition := "a property of the runs of a Veil model, declared with `temporal` and written as a formula of Veil's linear temporal logic"

glossary_term linked_temporal_property where
  display := "linked temporal property"
  definition := "said of an {acceptance_criterion}: a {temporal_property} that a spec links to the criterion with `formalizes` and its formula, inside the Veil model"

glossary_term linked_property where
  display := "linked property"
  definition := "said of an {acceptance_criterion}: a {veil_property} that a spec links to the criterion with `formalizes`, inside the Veil model"

glossary_term verification_level where
  display := "verification level"
  definition := "how strongly an {acceptance_criterion} is guaranteed: `untested`, `tested`, `modelChecked` or `proved`"

glossary_term area where
  definition := "a group of the requirements of a project, declared with a description and with a prefix of its own, which tells it apart from the other areas"

glossary_term show_next_id where
  display := "show the next ID"
  definition := "print the {requirement_id} that the next {declared_requirement} of an {area} is to get"

glossary_term area_prefix where
  display := "prefix of an area"
  definition := "what every {requirement_id} of an {area} starts with, before the underscore, such as `CORE` in `CORE_001`"

glossary_term ears_pattern where
  display := "pattern of EARS"
  definition := "the response that an {acceptance_criterion} states, and the conditions under which it applies, if there are any, each in a slot of its own after a keyword of EARS"

glossary_term trace_link_comment where
  display := "trace link comment"
  definition := "a line comment of the implementation or the tests that starts with `kukw:`, in any case, and is meant to link the code below it to the requirements and the specs, or to end the lines that such comments cover"

glossary_term link_range where
  display := "link range"
  definition := "the lines of a file that a {trace_link_comment} covers, from the comment on, which hold the code that it links"

glossary_term spec_link where
  display := "link of a spec"
  definition := "what is written with `formalizes` in a spec, to say that declarations formalize an {acceptance_criterion}, or that a declaration represents what a {term} names"

glossary_term code_entry where
  display := "entry of `code`"
  definition := "a table of the setting `code` of `kukw.config.toml`, which names files of the implementation or the tests and gives their line comment"

glossary_term code_pattern where
  display := "file pattern"
  definition := "a string in `files` of an {code_entry}, which names files relative to the root of the project, or, when it starts with `!`, excludes them"

glossary_term code_pattern_component where
  display := "component of a file pattern"
  definition := "one of the parts of a {code_pattern}, without the `!` at its start, that `/` separates, such as `*.lean` in `src/*.lean`"
