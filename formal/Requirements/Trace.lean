module

public import Kukw.Requirement

/-!
# Requirements: trace links

The requirements on how the artifacts of a project link to its requirements,
their acceptance criteria and the declarations of its specs, and how Kukw reads
and checks the links.
-/

/-- Trace links: how the artifacts of a project link to its requirements, their acceptance criteria and the declarations of its specs, and how Kukw reads and checks the links. -/
requirement_area TRACE

/--
Kukw shall let a spec link declarations to an individual acceptance criterion of
a requirement, and let a link to a theorem proved by hand state the proposition
that formalizes the criterion.
-/
requirement TRACE_001 where
  title := "Link specs to acceptance criteria"
  formalLevel := .none
  acceptance
    /-- Kukw shall accept as a link of a spec `formalizes` followed by an acceptance criterion `<ID>.<name>`, then `with` and one or more declarations separated by commas, or `as`, a proposition `<P>`, `with` and one theorem. -/
    criterion accepts_link
      shall "accept as a link of a spec `formalizes` followed by an acceptance criterion `<ID>.<name>`, then `with` and one or more declarations separated by commas, or `as`, a proposition `<P>`, `with` and one theorem"
    /-- When a spec declares `formalizes <ID>.<name> with <decl>, ...`, Kukw shall link the declarations to the criterion `<ID>.<name>`. -/
    criterion links
      when "a spec declares `formalizes <ID>.<name> with <decl>, ...`"
      shall "link the declarations to the criterion `<ID>.<name>`"
    /-- If a link names a requirement instead of one of its criteria, names more than one theorem after `as`, or has another form, Kukw shall report an error. -/
    criterion rejects_other_link
      if "a link names a requirement instead of one of its criteria, names more than one theorem after `as`, or has another form"
      shall "report an error"
    /-- If the criterion or a declaration that a link names does not exist, or the requirement of the criterion is withdrawn, Kukw shall report an error. -/
    criterion unresolved
      if "the criterion or a declaration that a link names does not exist, or the requirement of the criterion is withdrawn"
      shall "report an error"
    /-- If a link states as a proposition `<P>` that is not the type of the theorem after `with`, unfolding only reducible definitions, such as `>` for `<`, so that a proposition that holds only once a definition is computed does not match, Kukw shall report an error. -/
    criterion proposition_checked
      if "a link states as a proposition `<P>` that is not the type of the theorem after `with`, unfolding only reducible definitions, such as `>` for `<`, so that a proposition that holds only once a definition is computed does not match"
      shall "report an error"
    /-- If a link to a theorem has no `as`, or a link with `as` names a declaration that is not a theorem, such as a property of a Veil model, Kukw shall report an error. -/
    criterion proposition_needed
      if "a link to a theorem has no `as`, or a link with `as` names a declaration that is not a theorem, such as a property of a Veil model"
      shall "report an error"

/--
For a requirement whose decided formal level is "proved", Kukw shall take as the
proof of a linked property of a Veil model every theorem that `#gen_theorems`
adds for the verification conditions of its model, and `kukw check-axioms`
shall fail when this proof or a linked theorem is missing or depends on
`sorryAx`.
-/
requirement TRACE_002 where
  title := "Find the proofs of a requirement to be proved"
  formalLevel := .proved
  acceptance
    /-- While the decided formal level of a requirement is "proved", when `kukw check-axioms` checks a property of a Veil model that a spec links, inside its model, to a criterion of the requirement, Kukw shall take as the proof of the property every verification condition that Veil generates for the model, except the alternatives that it does not prove: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`. -/
    criterion veil_proof formalized
      while "the decided formal level of a requirement is \"proved\""
      when "`kukw check-axioms` checks a property of a Veil model that a spec links, inside its model, to a criterion of the requirement"
      shall "take as the proof of the property every verification condition that Veil generates for the model, except the alternatives that it does not prove: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`"
    /-- While the decided formal level of a requirement is "proved", if a theorem that `#gen_theorems` adds for a verification condition of the model of a property linked to a criterion of the requirement does not exist, such as when `#gen_theorems` is not run before the link, or such a linked property has no verification conditions, such as one linked before `#gen_spec`, Kukw shall fail the check of `kukw check-axioms`, naming the missing theorem. -/
    criterion missing_proof formalized
      while "the decided formal level of a requirement is \"proved\""
      if "a theorem that `#gen_theorems` adds for a verification condition of the model of a property linked to a criterion of the requirement does not exist, such as when `#gen_theorems` is not run before the link, or such a linked property has no verification conditions, such as one linked before `#gen_spec`"
      shall "fail the check of `kukw check-axioms`, naming the missing theorem"
    /-- While the decided formal level of a requirement is "proved", if a spec links to a criterion of the requirement a declaration that is neither a theorem nor a property of a Veil model linked inside its model, such as an action, a definition, or a property linked outside its model, Kukw shall fail the check of `kukw check-axioms`. -/
    criterion not_proof formalized
      while "the decided formal level of a requirement is \"proved\""
      if "a spec links to a criterion of the requirement a declaration that is neither a theorem nor a property of a Veil model linked inside its model, such as an action, a definition, or a property linked outside its model"
      shall "fail the check of `kukw check-axioms`"
    /-- While the decided formal level of a requirement is "proved", if a theorem linked to a criterion of the requirement, or a theorem that `#gen_theorems` adds for a verification condition of the model of a property linked to it, depends on `sorryAx`, Kukw shall fail the check of `kukw check-axioms`. -/
    criterion sorry_found formalized
      while "the decided formal level of a requirement is \"proved\""
      if "a theorem linked to a criterion of the requirement, or a theorem that `#gen_theorems` adds for a verification condition of the model of a property linked to it, depends on `sorryAx`"
      shall "fail the check of `kukw check-axioms`"
    /-- While the decided formal level of a requirement is below "proved", Kukw shall not fail the check of `kukw check-axioms` because a theorem linked to a criterion of the requirement, or one that proves a property linked to it, depends on `sorryAx`. -/
    criterion below_proved formalized
      while "the decided formal level of a requirement is below \"proved\""
      shall "not fail the check of `kukw check-axioms` because a theorem linked to a criterion of the requirement, or one that proves a property linked to it, depends on `sorryAx`"
    /-- When `kukw check-axioms` is run, Kukw shall name in its report each property linked to a criterion of a requirement whose decided formal level is "proved", with the number of theorems of its proof. -/
    criterion report tested "the report is output, at the boundary of the spec"
      when "`kukw check-axioms` is run"
      shall "name in its report each property linked to a criterion of a requirement whose decided formal level is \"proved\", with the number of theorems of its proof"

/--
Kukw shall report every acceptance criterion marked as formalized that no
`formalizes` links to.
-/
requirement TRACE_003 where
  title := "Report criteria to be formalized that no spec links to"
  formalLevel := .proved
  acceptance
    /-- When `kukw check-links` is run at the root of a project, Kukw shall read the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and not build them. -/
    criterion run_at_root tested "when it reads the build is at the boundary of the spec"
      when "`kukw check-links` is run at the root of a project"
      shall "read the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and not build them"
    /-- When `kukw check-links` is run at the root of a project, Kukw shall report as linked by no spec exactly the criteria marked `formalized`, of every declared requirement, that no `formalizes` links to. -/
    criterion reported formalized
      when "`kukw check-links` is run at the root of a project"
      shall "report as linked by no spec exactly the criteria marked `formalized`, of every declared requirement, that no `formalizes` links to"
    /-- When `kukw check-links` is run at the root of a project, Kukw shall exit with status 1 when it reports a criterion as linked by no spec, or anything that `TRACE_005` states, and with status 0 otherwise. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports a criterion as linked by no spec, or anything that `TRACE_005` states, and with status 0 otherwise"
    /-- While the directory of the formal base has no file `Specs.lean`, such as in a project that has requirements and no specs yet, when `kukw check-links` is run at the root of a project, Kukw shall read only the requirements of the modules that the root module `Requirements` imports, and report every criterion marked `formalized` of them. -/
    criterion without_specs tested "which modules it reads is at the boundary of the spec"
      while "the directory of the formal base has no file `Specs.lean`, such as in a project that has requirements and no specs yet"
      when "`kukw check-links` is run at the root of a project"
      shall "read only the requirements of the modules that the root module `Requirements` imports, and report every criterion marked `formalized` of them"
    /-- If `kukw check-links` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import has no build in the directory of the formal base, such as before the first `lake build`, Kukw shall print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the spec"
      if "`kukw check-links` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If `kukw check-links` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import was last built with another Lean version than `kukw`, Kukw shall print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1. -/
    criterion lean_version tested "the output and the exit status are at the boundary of the spec"
      if "`kukw check-links` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import was last built with another Lean version than `kukw`"
      shall "print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1"

/--
Kukw shall read a `kukw:` trace link comment of the implementation or the tests
into the kind of the link, the requirements or acceptance criteria it names,
and the spec declarations that it follows or checks.
-/
requirement TRACE_004 where
  title := "Read trace link comments with spec declarations"
  formalLevel := .none
  acceptance
    /-- Kukw shall read as a trace link the text of a line comment, without the characters that start the comment, that starts with the marker `kukw:`, matched without regard to case, after leading whitespace. -/
    criterion marker
      shall "read as a trace link the text of a line comment, without the characters that start the comment, that starts with the marker `kukw:`, matched without regard to case, after leading whitespace"
    /-- If the text of a line comment does not start with the marker `kukw:` after leading whitespace, Kukw shall not read it as a trace link, and report no error for it. -/
    criterion not_a_link
      if "the text of a line comment does not start with the marker `kukw:` after leading whitespace"
      shall "not read it as a trace link, and report no error for it"
    /-- Kukw shall accept after the marker the kind `implements` followed by one or more requirement IDs, such as `REQ_001`, or the kind `tests` followed by one or more acceptance criteria, such as `REQ_001.shows_next`, separated by commas. -/
    criterion references
      shall "accept after the marker the kind `implements` followed by one or more requirement IDs, such as `REQ_001`, or the kind `tests` followed by one or more acceptance criteria, such as `REQ_001.shows_next`, separated by commas"
    /-- Kukw shall accept after the references a semicolon, then `follows` after `implements` or `checks` after `tests`, and one or more full Lean names of spec declarations separated by commas, each written as identifiers separated by dots without `«»`, such as `RequirementIdText.lt_nextNumber`. -/
    criterion spec_declarations
      shall "accept after the references a semicolon, then `follows` after `implements` or `checks` after `tests`, and one or more full Lean names of spec declarations separated by commas, each written as identifiers separated by dots without `«»`, such as `RequirementIdText.lt_nextNumber`"
    /-- When Kukw reads a trace link, Kukw shall read it into its kind, its references and its spec declarations, in the order written. -/
    criterion read
      when "Kukw reads a trace link"
      shall "read it into its kind, its references and its spec declarations, in the order written"
    /-- If the text after the marker of a trace link does not have the form that it accepts, such as an unknown kind, no reference, a reference that is not a requirement ID after `implements` or not a criterion after `tests`, `checks` after `implements` or `follows` after `tests`, or no declaration after `follows` or `checks`, Kukw shall read the trace link into an error that says what is wrong. -/
    criterion malformed
      if "the text after the marker of a trace link does not have the form that it accepts, such as an unknown kind, no reference, a reference that is not a requirement ID after `implements` or not a criterion after `tests`, `checks` after `implements` or `follows` after `tests`, or no declaration after `follows` or `checks`"
      shall "read the trace link into an error that says what is wrong"

/--
Kukw shall check the `kukw:` trace link comments of the implementation and the
tests of a project against its formal base. It shall report:

- every comment of a wrong form;
- every requirement or acceptance criterion that a comment names and that is
  not declared, or that is withdrawn;
- every spec declaration that a comment names and that does not exist in the
  formal base, or that `checks` names and that is not a proposition;
- every criterion marked `tested` that no comment of a test links to.
-/
requirement TRACE_005 where
  title := "Check the trace link comments of the implementation and the tests"
  formalLevel := .proved
  acceptance
    /-- When `kukw check-links` is run at the root of a project, Kukw shall read the files that the setting `code` of `kukw.config.toml` names, read in each every line whose text, after leading whitespace, starts with the line comment of the file, read the rest of such a line as a trace link comment, and not lex the file otherwise, so that text in a string or in a block comment is read only if it is on such a line. -/
    criterion reads_comments tested "which files it reads is at the boundary of the spec"
      when "`kukw check-links` is run at the root of a project"
      shall "read the files that the setting `code` of `kukw.config.toml` names, read in each every line whose text, after leading whitespace, starts with the line comment of the file, read the rest of such a line as a trace link comment, and not lex the file otherwise, so that text in a string or in a block comment is read only if it is on such a line"
    /-- If `kukw check-links` is run at the root of a project and reads a trace link comment into an error, Kukw shall report the comment with that error. -/
    criterion malformed formalized
      if "`kukw check-links` is run at the root of a project and reads a trace link comment into an error"
      shall "report the comment with that error"
    /-- If `kukw check-links` is run at the root of a project and a requirement after `implements` is not declared in the formal base, Kukw shall report it, as withdrawn when it is withdrawn. -/
    criterion requirement_resolved formalized
      if "`kukw check-links` is run at the root of a project and a requirement after `implements` is not declared in the formal base"
      shall "report it, as withdrawn when it is withdrawn"
    /-- If `kukw check-links` is run at the root of a project and a reference after `tests` is not a declared criterion of a declared requirement, Kukw shall report it, as withdrawn when its requirement is withdrawn. -/
    criterion criterion_resolved formalized
      if "`kukw check-links` is run at the root of a project and a reference after `tests` is not a declared criterion of a declared requirement"
      shall "report it, as withdrawn when its requirement is withdrawn"
    /-- If `kukw check-links` is run at the root of a project and a name after `follows` or `checks` is not a declaration of a module of the formal base that it reads, such as a declaration of Kukw or of another dependency of the formal base, Kukw shall report it. -/
    criterion declaration_resolved formalized
      if "`kukw check-links` is run at the root of a project and a name after `follows` or `checks` is not a declaration of a module of the formal base that it reads, such as a declaration of Kukw or of another dependency of the formal base"
      shall "report it"
    /-- If `kukw check-links` is run at the root of a project and a name after `checks` is a declaration of the formal base that is neither a theorem nor a property of a Veil model, recognized as `formalizes` recognizes a property, Kukw shall report it. -/
    criterion checks_proposition formalized
      if "`kukw check-links` is run at the root of a project and a name after `checks` is a declaration of the formal base that is neither a theorem nor a property of a Veil model, recognized as `formalizes` recognizes a property"
      shall "report it"
    /-- If `kukw check-links` is run at the root of a project and no well-formed `tests` comment names a criterion marked `tested` of a declared requirement, Kukw shall report the criterion. -/
    criterion untested formalized
      if "`kukw check-links` is run at the root of a project and no well-formed `tests` comment names a criterion marked `tested` of a declared requirement"
      shall "report the criterion"
    /-- When `kukw check-links` is run at the root of a project, Kukw shall report nothing else from the comments: no criterion marked `formalized` or without a mark for lack of a test, no comment whose references and declarations all resolve, and no text that is not read as a trace link. -/
    criterion nothing_else formalized
      when "`kukw check-links` is run at the root of a project"
      shall "report nothing else from the comments: no criterion marked `formalized` or without a mark for lack of a test, no comment whose references and declarations all resolve, and no text that is not read as a trace link"
    /-- When `kukw check-links` is run at the root of a project, Kukw shall name in its report the file and the line of each comment that it reports, and the number of trace link comments and of criteria marked `tested` that it checked. -/
    criterion report tested "the report is output, at the boundary of the spec"
      when "`kukw check-links` is run at the root of a project"
      shall "name in its report the file and the line of each comment that it reports, and the number of trace link comments and of criteria marked `tested` that it checked"
    /-- While `kukw.config.toml` has no setting `code`, when `kukw check-links` is run at the root of a project, Kukw shall read no files, say in the report that it read no comments because the setting is missing, and check as if no comment existed, so that every criterion marked `tested` is reported. -/
    criterion not_configured tested "which files it reads is at the boundary of the spec"
      while "`kukw.config.toml` has no setting `code`"
      when "`kukw check-links` is run at the root of a project"
      shall "read no files, say in the report that it read no comments because the setting is missing, and check as if no comment existed, so that every criterion marked `tested` is reported"
    /-- If `kukw check-links` is run at the root of a project and a file that it reads cannot be read, or is not valid UTF-8, Kukw shall print on standard error which file and why, print nothing on standard output, and exit with status 1. -/
    criterion unreadable_file tested "the output and the exit status are at the boundary of the spec"
      if "`kukw check-links` is run at the root of a project and a file that it reads cannot be read, or is not valid UTF-8"
      shall "print on standard error which file and why, print nothing on standard output, and exit with status 1"
    /-- When `kukw check-links` is run at the root of a project, Kukw shall exit with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing here and nothing that `TRACE_003` states. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing here and nothing that `TRACE_003` states"
