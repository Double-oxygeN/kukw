module

public import Kukw.Requirement
public import Requirements.Glossary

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
- the links of the specs and the tests to each criterion, its implementation, and
  the links that are missing;
- the declarations that formalize each criterion, as the specs write them;
- the words of the propositions of each formalized criterion, each with the term
  that it represents and the implementation that follows it;
- the terms of the glossary that its criteria refer to, with their definitions,
  the declaration of the specs that represents what each of them names,
  the implementation that follows it, and the links that are missing.

An ID that is withdrawn is shown as withdrawn, with the reason, when it is given
and with `--all`.

It shows, and does not check: checking is the task of `kukw check-links`.
-/
requirement VIEW_001 where
  title := "Show requirements for review"
  acceptance
    /-- `kukw show-requirements` takes IDs or `--all`, and at most one of `--color` and `--no-color`; an option given more than once counts once. -/
    criterion accepts_arguments tested
      shall "accept as the arguments of `kukw show-requirements` an {requirement_id}, or several, or `--all`, together with at most one of `--color` and `--no-color`, and take an option that is given more than once as given once"
    /-- With other arguments, `kukw show-requirements` prints its usage and exits with status 1. -/
    criterion rejects_other_arguments tested
      if "`kukw show-requirements` is run with arguments of another form, such as neither an ID nor `--all`, `--all` with an ID, both `--color` and `--no-color`, a {area_prefix} or a criterion"
      shall "print its usage on standard error, print nothing on standard output, and exit with status 1"
    /-- Given IDs, it shows the requirements with these IDs, or the withdrawn IDs, each once, in the order they are first given. -/
    criterion given_requirements proved
      when "`kukw show-requirements` is run at the root of a project with IDs as arguments that it accepts"
      shall "show for each ID that is given the requirement with this ID, or the ID as withdrawn, each once, in the order in which the IDs are first given"
    /-- With `--all`, it shows every requirement and every withdrawn ID, in the order of the IDs. -/
    criterion all_requirements proved
      when "`kukw show-requirements` is run at the root of a project with `--all`, and arguments that it accepts"
      shall "show every requirement and every withdrawn ID, in the order of the IDs: by the {area_prefix} with which they start, then by their number"
    /-- An ID that is neither declared nor withdrawn is reported, and nothing is shown. -/
    criterion undeclared_id tested
      if "`kukw show-requirements` is run at the root of a project with arguments that it accepts and an {requirement_id} that is given is not {used_id}"
      shall "print every such ID on standard error, or the error that another criterion states, such as `PROJ_003.not_built`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- Each requirement is shown with its ID, title and statement, and the numbers of its criteria at each verification level and of its missing links. -/
    criterion summary tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each {declared_requirement} that it shows its {requirement_id}, its title, its statement, the number of its criteria at each {verification_level}, and the number of its missing links, where a criterion or a term that lacks two links counts twice"
    /-- Each criterion is shown with its name, doc comment, pattern of EARS and verification level. -/
    criterion criterion_shown tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each {acceptance_criterion} that it shows its name, its doc comment, its {ears_pattern} and its {verification_level}"
    /-- The pattern of a criterion is written out as one English sentence in upper case, with the subject `THE SYSTEM`. -/
    criterion pattern_sentence tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "write out the {ears_pattern} of each criterion that it shows as one sentence: the clauses of its slots in the order `WHERE`, `WHILE`, `WHEN` or `IF`, then `THE SYSTEM SHALL`, separated by commas, with `THEN` before `THE SYSTEM SHALL` after a clause of `IF`, the keywords in upper case and the text of each slot as written, whatever its language, except that a reference to a term is shown as its display name, or as its reference name when it has none, and `\\\{` as `\{`"
    /-- With colors, a reference to a term has a color of its own in the sentence. -/
    criterion term_color tested
      while "the output has colors"
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show each reference to a term in the {ears_pattern} of a criterion in a color that nothing else in the sentence has"
    /-- Each requirement is shown with exactly the terms that its criteria refer to, directly or through definitions. -/
    criterion terms_shown proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each requirement that it shows exactly the terms that its criteria refer to, directly or through the definitions of other terms, each once"
    /-- Each term is shown with its reference name, its display name and its definition. -/
    criterion term_shown tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each {term} that it shows its reference name, its display name if it has one, and its definition"
    /-- Each term is shown with exactly the declarations that link to it with `formalizes`. -/
    criterion term_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each term that it shows exactly the declarations that link to it with `formalizes`"
    /-- Each criterion is shown with exactly the declarations that link to it with `formalizes`. -/
    criterion spec_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows exactly the declarations that link to it with `formalizes`"
    /-- Each criterion is shown with the file and the range of exactly the well-formed `tests` comments that name it, with their `checks`. -/
    criterion test_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows the file, and the first and the last line of the {link_range}, of exactly the well-formed `tests` comments that name it, each with the names after `checks` as written"
    /-- Each criterion is shown with the file and the range of exactly the well-formed `follows` comments that show that it is implemented. -/
    criterion implementation_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows the file, and the first and the last line of the {link_range}, of exactly the well-formed `follows` comments that name a declaration that `TRACE_007.shows_implementation` gives for the criterion, each with the names after `follows` as written"
    /-- Each formalized criterion is shown with the words of its propositions, each once, with the term that it represents, and the comments that follow it. -/
    criterion words proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each criterion that it shows whose decided {verification_level} is `modelChecked` or `proved` exactly the words of its propositions that `TRACE_007.written_words` gives, each once, with the term to which a {spec_link} links it, if there is one, and the file, and the first and the last line of the {link_range}, of exactly the well-formed `follows` comments that name it"
    /-- The words stand below the criterion. A word that represents no term, or that no comment follows, is shown as such, and not as a missing link, also when `code` is not set. -/
    criterion words_shown tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show the words of the propositions below their criterion in the order in which they are first written, say of each that represents no term and of each that no comment follows that this is so, and count neither as a missing link"
    /-- Each term is shown with the file and the range of exactly the well-formed `follows` comments that name a declaration that a spec links to it. -/
    criterion term_implementations proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each term that it shows the file, and the first and the last line of the {link_range}, of exactly the well-formed `follows` comments that name a declaration that a {spec_link} links to the term, each with the names after `follows` as written"
    /-- What `kukw check-links` reports as missing for a criterion or a term is shown as missing here too. -/
    criterion missing_links proved
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show as missing exactly what `kukw check-links` reports, for each criterion that it shows, by `TRACE_003.reported`, `TRACE_003.no_property`, `TRACE_005.missing_test`, `TRACE_007.missing_implementation` and `TRACE_007.unused_declaration`, and, for each term that it shows, by `TRACE_007.unfollowed_declaration` and `TRACE_007.unrepresented_term`"
    /-- The links of a criterion or a term, and those that are missing, stand below it, each with a label that says what it is. -/
    criterion links_shown tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show below each criterion and each term that it shows its links and the links that it shows as missing, each with a label that tells apart what formalizes a criterion or represents a term, the implementation, the tests, and what is missing, and with what is missing"
    /-- A trace link comment of a wrong form is neither shown nor reported. -/
    criterion malformed_comment proved
      if "`kukw show-requirements` is run at the root of a project with arguments that it accepts and reads a {trace_link_comment} into an error"
      shall "not show the comment, and not report it"
    /-- Each declaration linked to a criterion or a term is shown with its name, doc comment and module, and, as the spec writes it, the proposition of a theorem, the formula of a temporal property of a Veil model linked with it, the expression of another property, a declaration linked to a term, or the declaration of an action or another declaration of a Veil model whose text Veil keeps. -/
    criterion formal_definitions tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each declaration that links with `formalizes` to a criterion or to a term that it shows its name, its doc comment if it has one, and its module, and, as written in the spec, the proposition after `as` of a theorem, the formula after `as` of a {linked_temporal_property}, the expression of a {linked_property}, a declaration that is linked to a term, without its doc comment, or the text of the declaration of an action, a transition, a procedure, the initializer, an assumption or a trusted invariant of a Veil model linked inside its model, and only its name, its doc comment and its module for any other declaration, such as a ghost relation of a Veil model that is linked to a criterion"
    /-- A withdrawn ID is shown as withdrawn, with the reason. -/
    criterion withdrawn tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "show for each {requirement_id} that it shows and that is {withdrawn} that it is withdrawn, and the reason of its withdrawal"
    /-- `kukw show-requirements` reads the requirements, and the specs when the formal base has any. -/
    criterion run_at_root tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "read the {requirement_modules} and the {spec_modules}, and no other module"
    /-- It reads the trace link comments of the files that `code` names, as `kukw check-links` reads them. -/
    criterion reads_comments tested
      when "`kukw show-requirements` is run at the root of a project with arguments that it accepts"
      shall "read each {trace_link_comment} of the files that the setting `code` of `kukw.config.toml` names, as `kukw check-links` reads it"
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
