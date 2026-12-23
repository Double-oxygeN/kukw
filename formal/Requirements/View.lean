module

public import Kukw.Requirement

/-!
# Requirements: views

The requirements on how Kukw shows the formal base of a project: its
requirements, their acceptance criteria and their links.
-/

/-- Views: how Kukw shows the formal base of a project, its requirements, their acceptance criteria and their links. -/
requirement_area VIEW

/--
With `kukw show-requirements`, run at the root of a project, Kukw shall show the
requirements of its formal base whose IDs are given, or every requirement with
`--all`, in a form that is easy to read in review, in a terminal:

- its summary: its ID, its title, its statement, and the number of its criteria
  at each verification level and of its missing links;
- each of its acceptance criteria, with its pattern of EARS written out as one
  sentence, and its verification level;
- the links of each criterion, from the specs, the implementation and the
  tests, and the links that are missing;
- the declarations that formalize each criterion, as the specs write them;
- the terms of the glossary that its criteria refer to, with their definitions.

It shows, and does not check: checking is the task of `kukw check-links`.
-/
requirement VIEW_001 where
  title := "Show requirements for review"
  acceptance
    /-- `kukw show-requirements` takes IDs of requirements or `--all`, and at most one of `--color` and `--no-color`; an option given more than once counts once. -/
    criterion accepts_arguments tested
      shall "accept as the arguments of `kukw show-requirements` one or more IDs of requirements, or `--all`, together with at most one of `--color` and `--no-color`, and take an option that is given more than once as given once"
    /-- With other arguments, `kukw show-requirements` prints its usage and exits with status 1. -/
    criterion rejects_other_arguments tested
      if "`kukw show-requirements` is run with arguments of another form, such as neither an ID nor `--all`, `--all` with an ID, both `--color` and `--no-color`, an area prefix or a criterion"
      shall "print its usage on standard error, print nothing on standard output, and exit with status 1"
    /-- Given IDs, it shows those requirements, each once, in the order they are first given. -/
    criterion given_requirements proved
      when "`kukw show-requirements` is run at the root of a project with IDs as arguments that it accepts"
      shall "show the requirements with the IDs that are given, each once, in the order in which they are first given"
    /-- With `--all`, it shows every declared and withdrawn requirement, in the order of their IDs. -/
    criterion all_requirements proved
      when "`kukw show-requirements` is run at the root of a project with `--all`, and arguments that it accepts"
      shall "show every declared and every withdrawn requirement, in the order of their IDs: by the prefix of their area, then by their number"
    /-- An ID that is neither declared nor withdrawn is reported, and nothing is shown. -/
    criterion undeclared_id tested
      if "`kukw show-requirements` is run at the root of a project with arguments that it accepts and an ID that is given is neither declared nor withdrawn"
      shall "print every such ID on standard error, print nothing on standard output, and exit with status 1"
    /-- Each declared requirement is shown with its ID, title and statement, and the numbers of its criteria at each verification level and of its missing links. -/
    criterion summary tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each declared requirement that it shows its ID, its title, its statement, the number of its criteria at each verification level, and the number of its missing links"
    /-- Each criterion is shown with its name, doc comment, pattern of EARS and verification level. -/
    criterion criterion_shown tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows its name, its doc comment, its pattern of EARS and its verification level"
    /-- The pattern of a criterion is written out as one English sentence in upper case, with the subject `THE SYSTEM`. -/
    criterion pattern_sentence tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "write out the pattern of each criterion that it shows as one sentence: the clauses of its slots in the order `WHERE`, `WHILE`, `WHEN` or `IF`, then `THE SYSTEM SHALL`, separated by commas, with `THEN` before `THE SYSTEM SHALL` after a clause of `IF`, the keywords in upper case and the text of each slot as written, whatever its language, except that a reference to a term is shown as its display name, or as its reference name when it has none, and `\\\{` as `\{`"
    /-- With colors, a reference to a term has a color of its own in the sentence. -/
    criterion term_color tested
      while "the output has colors"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show each reference to a term in the pattern of a criterion in a color that nothing else in the sentence has"
    /-- Each declared requirement is shown with exactly the terms that its criteria refer to, directly or through definitions, with their names and definitions. -/
    criterion terms_shown proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each declared requirement that it shows exactly the terms that its criteria refer to, directly or through the definitions of other terms, each once, with its reference name, its display name if it has one, and its definition"
    /-- Each criterion is shown with exactly the declarations that link to it with `formalizes`. -/
    criterion spec_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows exactly the declarations that link to it with `formalizes`"
    /-- Each criterion is shown with the place of exactly the well-formed `tests` comments that name it, with their `checks`. -/
    criterion test_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows the file and the line of exactly the well-formed `tests` comments that name it, each with the names after `checks` as written"
    /-- Each declared requirement is shown with the place of exactly the well-formed `implements` comments that name it, with their `follows`. -/
    criterion implementation_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each declared requirement that it shows the file and the line of exactly the well-formed `implements` comments that name it, each with the names after `follows` as written"
    /-- The missing links are exactly those of a criterion at `proved` without a spec, at `modelChecked` without a property of a Veil model, or at `tested` without a test. -/
    criterion missing_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show as missing exactly the criteria that it shows whose decided verification level is `proved` and that no `formalizes` links to, those at `modelChecked` to which no property of a Veil model is linked inside its model, and those at `tested` that no well-formed `tests` comment names"
    /-- A trace link comment of a wrong form is neither shown nor reported. -/
    criterion malformed_comment proved
      if "`kukw show-requirements` is run at the root of a project with arguments that it accepts and reads a trace link comment into an error"
      shall "not show the comment, and not report it"
    /-- Each linked declaration is shown with its name, doc comment and module, and the proposition, the expression or the declaration as the spec writes it: of a theorem, of a property of a Veil model, or of an action or another declaration of a Veil model whose text Veil keeps. -/
    criterion formal_definitions tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each declaration that links with `formalizes` to a criterion that it shows its name, its doc comment and its module, and, as written in the spec, the proposition after `as` of a theorem, the expression of a property of a Veil model linked inside its model, or the text of the declaration of an action, a transition, a procedure, the initializer, an assumption or a trusted invariant of a Veil model linked inside its model, and only its name, its doc comment and its module for any other declaration, such as a ghost relation of a Veil model"
    /-- A withdrawn requirement is shown as withdrawn, with the reason. -/
    criterion withdrawn tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each withdrawn requirement that it shows that it is withdrawn, and the reason of its withdrawal"
    /-- `kukw show-requirements` reads the requirements and the specs that the root modules import, as they were last built, without building them. -/
    criterion run_at_root tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "read the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and not build them"
    /-- Without `Specs.lean`, it reads only the requirements, and shows every criterion at `proved` as missing a spec and every criterion at `modelChecked` as missing a property. -/
    criterion without_specs tested
      while "the directory of the formal base has no file `Specs.lean`"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "read only the requirements of the modules that the root module `Requirements` imports, and show every criterion at `proved` as missing a spec, and every criterion at `modelChecked` as missing a property"
    /-- Before the formal base is built, it says only that it is not built and that `lake build` in its directory builds it, and exits with status 1. -/
    criterion not_built tested
      if "`kukw show-requirements` is run with arguments that it accepts and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If the formal base was last built with another Lean version than `kukw`, it names both versions, says that they must match, and exits with status 1. -/
    criterion lean_version tested
      if "`kukw show-requirements` is run with arguments that it accepts and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import was last built with another Lean version than `kukw`"
      shall "print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1"
    /-- It reads the trace link comments of the files that `code` names, as `kukw check-links` reads them. -/
    criterion reads_comments tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "read the trace link comments of the files that the setting `code` of `kukw.config.toml` names, as `kukw check-links` reads them"
    /-- Without `code`, it reads no files, says why, and shows every criterion at `tested` as missing a test. -/
    criterion not_configured tested
      while "`kukw.config.toml` has no setting `code`"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "read no files, say that it read no comments because the setting is missing, and show every criterion at `tested` as missing a test"
    /-- If a file cannot be read or is not valid UTF-8, it names the file, says why, and exits with status 1. -/
    criterion unreadable_file tested
      if "`kukw show-requirements` is run at the root of a project with arguments that it accepts and a file that it reads cannot be read, or is not valid UTF-8"
      shall "print on standard error which file and why, print nothing on standard output, and exit with status 1"
    /-- On a terminal, without `NO_COLOR` and without a color option, the output has colors. -/
    criterion colors_on_terminal tested
      while "standard output is a terminal and the environment variable `NO_COLOR` is not set to a non-empty value"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts, without `--color` and `--no-color`"
      shall "show its output with colors"
    /-- Elsewhere than on a terminal, without a color option, the output has no colors. -/
    criterion no_colors_elsewhere tested
      while "standard output is not a terminal"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts, without `--color` and `--no-color`"
      shall "show its output without colors"
    /-- With `NO_COLOR` set and without a color option, the output has no colors. -/
    criterion no_color_variable tested
      while "the environment variable `NO_COLOR` is set to a non-empty value"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts, without `--color` and `--no-color`"
      shall "show its output without colors"
    /-- With `--color`, the output has colors. -/
    criterion color_option tested
      when "`kukw show-requirements` is run at the root of a project with `--color`, and arguments that it accepts"
      shall "show its output with colors, whatever standard output is and whatever `NO_COLOR` is"
    /-- With `--no-color`, the output has no colors. -/
    criterion no_color_option tested
      when "`kukw show-requirements` is run at the root of a project with `--no-color`, and arguments that it accepts"
      shall "show its output without colors, whatever standard output is"
    /-- Long lines are not wrapped. -/
    criterion not_wrapped tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "not wrap its lines to the width of the terminal"
    /-- It exits with status 0, also when a link is missing. -/
    criterion exit_status tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "exit with status 0, also when it shows a missing link"
