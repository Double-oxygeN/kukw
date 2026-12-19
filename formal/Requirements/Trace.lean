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
  acceptance
    /-- A spec links declarations to a criterion with `formalizes <ID>.<name> with <decl>, …`, or one theorem with the proposition that it proves, `formalizes <ID>.<name> as <P> with <thm>`. -/
    criterion accepts_link tested
      shall "accept as a link of a spec `formalizes` followed by an acceptance criterion `<ID>.<name>`, then `with` and one or more declarations separated by commas, or `as`, a proposition `<P>`, `with` and one theorem"
    /-- `formalizes <ID>.<name> with <decl>, …` links the declarations to the criterion. -/
    criterion links tested
      when "a spec declares `formalizes <ID>.<name> with <decl>, ...`"
      shall "link the declarations to the criterion `<ID>.<name>`"
    /-- A link that names a requirement instead of one of its criteria, names several theorems after `as`, or has another form is an error. -/
    criterion rejects_other_link tested
      if "a link names a requirement instead of one of its criteria, names more than one theorem after `as`, or has another form"
      shall "report an error"
    /-- A link to a criterion or a declaration that does not exist, or to a criterion of a withdrawn requirement, is an error. -/
    criterion unresolved tested
      if "the criterion or a declaration that a link names does not exist, or the requirement of the criterion is withdrawn"
      shall "report an error"
    /-- The proposition after `as` must be the type of the theorem, unfolding only reducible definitions; otherwise the link is an error. -/
    criterion proposition_checked tested
      if "a link states as a proposition `<P>` that is not the type of the theorem after `with`, unfolding only reducible definitions, such as `>` for `<`, so that a proposition that holds only once a definition is computed does not match"
      shall "report an error"
    /-- A link to a theorem without `as`, or a link with `as` to a declaration that is not a theorem, is an error. -/
    criterion proposition_needed tested
      if "a link to a theorem has no `as`, or a link with `as` names a declaration that is not a theorem, such as a property of a Veil model"
      shall "report an error"

/--
For an acceptance criterion whose decided verification level is `proved`, Kukw
shall take as the proof of a linked property of a Veil model every theorem that
`#gen_theorems` adds for the verification conditions of its model, and
`kukw check-axioms` shall fail when this proof or a linked theorem is missing or
depends on `sorryAx`.
-/
requirement TRACE_002 where
  title := "Find the proofs of a criterion to be proved"
  acceptance
    /-- For a criterion to be proved, the proof of a property of a Veil model that is linked to it inside its model is every verification condition that Veil generates for the model, except the alternatives that Veil does not prove: for the initializer and every action, one for each property and invariant, and one for `doesNotThrow`. -/
    criterion veil_proof proved
      while "the decided verification level of a criterion is `proved`"
      when "`kukw check-axioms` checks a property of a Veil model that a spec links, inside its model, to the criterion"
      shall "take as the proof of the property every verification condition that Veil generates for the model, except the alternatives that it does not prove: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`"
    /-- For a criterion to be proved, `kukw check-axioms` fails and names the theorem when a theorem of the proof of a linked property is missing, or when the property has no verification conditions. -/
    criterion missing_proof proved
      while "the decided verification level of a criterion is `proved`"
      if "a theorem that `#gen_theorems` adds for a verification condition of the model of a property linked to the criterion does not exist, such as when `#gen_theorems` is not run before the link, or such a linked property has no verification conditions, such as one linked before `#gen_spec`"
      shall "fail the check of `kukw check-axioms`, naming the missing theorem"
    /-- For a criterion to be proved, a linked theorem, or a theorem of the proof of a linked property, that depends on `sorryAx` fails the check of `kukw check-axioms`. -/
    criterion sorry_found proved
      while "the decided verification level of a criterion is `proved`"
      if "a theorem linked to the criterion, or a theorem that `#gen_theorems` adds for a verification condition of the model of a property linked to it, depends on `sorryAx`"
      shall "fail the check of `kukw check-axioms`"
    /-- For a criterion below `proved`, proofs that depend on `sorryAx` do not fail the check of `kukw check-axioms`. -/
    criterion below_proved proved
      while "the decided verification level of a criterion is below `proved`"
      shall "not fail the check of `kukw check-axioms` because a theorem linked to the criterion, or one that proves a property linked to it, depends on `sorryAx`"
    /-- The report of `kukw check-axioms` names each property linked to a criterion to be proved, with the number of theorems of its proof. -/
    criterion report tested
      when "`kukw check-axioms` is run"
      shall "name in its report each property linked to a criterion whose decided verification level is `proved`, with the number of theorems of its proof"

/--
Kukw shall report every acceptance criterion whose decided verification level
is `proved` that no `formalizes` links to, every criterion at `modelChecked`
to which no property of a Veil model is linked, and every link that the level
of its criterion does not allow.
-/
requirement TRACE_003 where
  title := "Report criteria to be formalized that no spec covers"
  acceptance
    /-- `kukw check-links` reads the requirements and the specs that the root modules `Requirements` and `Specs` import, as they were last built, without building them. -/
    criterion run_at_root tested
      when "`kukw check-links` is run at the root of a project"
      shall "read the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and not build them"
    /-- `kukw check-links` reports exactly the criteria at `proved` that no `formalizes` links to. -/
    criterion reported proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as linked by no spec exactly the criteria whose decided verification level is `proved`, of every declared requirement, that no `formalizes` links to"
    /-- `kukw check-links` reports exactly the criteria at `modelChecked` to which no property of a Veil model is linked inside its model. -/
    criterion no_property proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as model checked by no property exactly the criteria whose decided verification level is `modelChecked`, of every declared requirement, to which no property of a Veil model is linked inside its model"
    /-- `kukw check-links` reports each link to a criterion at `modelChecked` of a declaration that is not a declaration of a Veil model, linked inside that model. -/
    criterion outside_model proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided verification level is `modelChecked` a declaration that is not a declaration of a Veil model linked inside that model, such as a theorem, a definition, or a property linked outside its model"
      shall "report the link, with the criterion and the declaration"
    /-- `kukw check-links` reports each link to a criterion at `proved` of a declaration that is neither a theorem nor a property of a Veil model linked inside its model. -/
    criterion not_proof proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided verification level is `proved` a declaration that is neither a theorem nor a property of a Veil model linked inside its model, such as an action, a definition, or a property linked outside its model"
      shall "report the link, with the criterion and the declaration"
    /-- `kukw check-links` exits with status 1 when it reports anything that this requirement or `TRACE_005` states, and with status 0 otherwise. -/
    criterion exit_status tested
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports a criterion as linked by no spec or as model checked by no property, a link that the level of its criterion does not allow, or anything that `TRACE_005` states, and with status 0 otherwise"
    /-- Without `Specs.lean`, `kukw check-links` reads only the requirements, and reports every criterion at `proved` as linked by no spec and every criterion at `modelChecked` as model checked by no property. -/
    criterion without_specs tested
      while "the directory of the formal base has no file `Specs.lean`, such as in a project that has requirements and no specs yet"
      when "`kukw check-links` is run at the root of a project"
      shall "read only the requirements of the modules that the root module `Requirements` imports, and report every criterion at `proved` of them as linked by no spec, and every criterion at `modelChecked` of them as model checked by no property"
    /-- Before the formal base is built, `kukw check-links` says only that it is not built and that `lake build` in its directory builds it, and exits with status 1. -/
    criterion not_built tested
      if "`kukw check-links` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If the formal base was last built with another Lean version than `kukw`, `kukw check-links` names both versions, says that they must match, and exits with status 1. -/
    criterion lean_version tested
      if "`kukw check-links` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import was last built with another Lean version than `kukw`"
      shall "print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1"

/--
Kukw shall read a `kukw:` trace link comment of the implementation or the tests
into the kind of the link, the requirements or acceptance criteria it names,
and the spec declarations that it follows or checks.
-/
requirement TRACE_004 where
  title := "Read trace link comments with spec declarations"
  acceptance
    /-- The text of a line comment that starts with `kukw:`, in any case and after leading whitespace, is a trace link. -/
    criterion marker proved
      shall "read as a trace link the text of a line comment, without the characters that start the comment, that starts with the marker `kukw:`, matched without regard to case, after leading whitespace"
    /-- Other text of a line comment is not a trace link, and is not an error. -/
    criterion not_a_link proved
      if "the text of a line comment does not start with the marker `kukw:` after leading whitespace"
      shall "not read it as a trace link, and report no error for it"
    /-- After the marker comes `implements` with requirement IDs, or `tests` with acceptance criteria, separated by commas. -/
    criterion references proved
      shall "accept after the marker the kind `implements` followed by one or more requirement IDs, such as `REQ_001`, or the kind `tests` followed by one or more acceptance criteria, such as `REQ_001.shows_next`, separated by commas"
    /-- The references may be followed by a semicolon, `follows` after `implements` or `checks` after `tests`, and the full Lean names of spec declarations, separated by commas. -/
    criterion spec_declarations proved
      shall "accept after the references a semicolon, then `follows` after `implements` or `checks` after `tests`, and one or more full Lean names of spec declarations separated by commas, each written as identifiers separated by dots without `«»`, such as `RequirementIdText.lt_nextNumber`"
    /-- A trace link is read into its kind, its references and its spec declarations, in the order written. -/
    criterion read proved
      when "Kukw reads a trace link"
      shall "read it into its kind, its references and its spec declarations, in the order written"
    /-- A trace link of another form is read into an error. -/
    criterion malformed proved
      if "the text after the marker of a trace link does not have the form that it accepts, such as an unknown kind, no reference, a reference that is not a requirement ID after `implements` or not a criterion after `tests`, `checks` after `implements` or `follows` after `tests`, or no declaration after `follows` or `checks`"
      shall "read the trace link into an error"
    /-- The error of a trace link of another form says what is wrong. -/
    criterion malformed_message tested
      if "the text after the marker of a trace link does not have the form that it accepts, such as an unknown kind, no reference, a reference that is not a requirement ID after `implements` or not a criterion after `tests`, `checks` after `implements` or `follows` after `tests`, or no declaration after `follows` or `checks`"
      shall "say in the error what is wrong"

/--
Kukw shall check the `kukw:` trace link comments of the implementation and the
tests of a project against its formal base. It shall report:

- every comment of a wrong form;
- every requirement or acceptance criterion that a comment names and that is
  not declared, or that is withdrawn;
- every spec declaration that a comment names and that does not exist in the
  formal base, or that `checks` names and that is not a proposition;
- every criterion whose decided verification level is `tested` that no comment
  of a test links to.
-/
requirement TRACE_005 where
  title := "Check the trace link comments of the implementation and the tests"
  acceptance
    /-- `kukw check-links` reads the trace link comments of the files that `code` names: the rest of each line that starts with the line comment of its file after leading whitespace, without lexing the file otherwise. -/
    criterion reads_comments tested
      when "`kukw check-links` is run at the root of a project"
      shall "read the files that the setting `code` of `kukw.config.toml` names, read in each every line whose text, after leading whitespace, starts with the line comment of the file, read the rest of such a line as a trace link comment, and not lex the file otherwise, so that text in a string or in a block comment is read only if it is on such a line"
    /-- `kukw check-links` reports each trace link comment of a wrong form, with its error. -/
    criterion malformed proved
      if "`kukw check-links` is run at the root of a project and reads a trace link comment into an error"
      shall "report the comment with that error"
    /-- `kukw check-links` reports each requirement after `implements` that is not declared, as withdrawn when it is withdrawn. -/
    criterion requirement_resolved proved
      if "`kukw check-links` is run at the root of a project and a requirement after `implements` is not declared in the formal base"
      shall "report it, as withdrawn when it is withdrawn"
    /-- `kukw check-links` reports each reference after `tests` that is not a declared criterion, as withdrawn when its requirement is withdrawn. -/
    criterion criterion_resolved proved
      if "`kukw check-links` is run at the root of a project and a reference after `tests` is not a declared criterion of a declared requirement"
      shall "report it, as withdrawn when its requirement is withdrawn"
    /-- `kukw check-links` reports each name after `follows` or `checks` that is not a declaration of the formal base. -/
    criterion declaration_resolved proved
      if "`kukw check-links` is run at the root of a project and a name after `follows` or `checks` is not a declaration of a module of the formal base that it reads, such as a declaration of Kukw or of another dependency of the formal base"
      shall "report it"
    /-- `kukw check-links` reports each name after `checks` that is neither a theorem nor a property of a Veil model. -/
    criterion checks_proposition proved
      if "`kukw check-links` is run at the root of a project and a name after `checks` is a declaration of the formal base that is neither a theorem nor a property of a Veil model, recognized as `formalizes` recognizes a property"
      shall "report it"
    /-- `kukw check-links` reports each criterion at `tested` that no well-formed `tests` comment names. -/
    criterion missing_test proved
      if "`kukw check-links` is run at the root of a project and no well-formed `tests` comment names a criterion whose decided verification level is `tested`, of a declared requirement"
      shall "report the criterion"
    /-- `kukw check-links` reports nothing else from the comments: not a missing test of a criterion that is not at `tested`, not a comment whose names all resolve, and not text that is not a trace link. -/
    criterion nothing_else proved
      when "`kukw check-links` is run at the root of a project"
      shall "report nothing else from the comments: no criterion at `untested`, `modelChecked` or `proved` for lack of a test, no comment whose references and declarations all resolve, and no text that is not read as a trace link"
    /-- The report of `kukw check-links` names the file and the line of each reported comment, and counts the comments and the criteria at `tested` that it checked. -/
    criterion report tested
      when "`kukw check-links` is run at the root of a project"
      shall "name in its report the file and the line of each comment that it reports, and the number of trace link comments and of criteria at `tested` that it checked"
    /-- Without `code`, `kukw check-links` reads no files, says why in its report, and reports every criterion at `tested`. -/
    criterion not_configured tested
      while "`kukw.config.toml` has no setting `code`"
      when "`kukw check-links` is run at the root of a project"
      shall "read no files, say in the report that it read no comments because the setting is missing, and check as if no comment existed, so that every criterion at `tested` is reported"
    /-- If a file cannot be read or is not valid UTF-8, `kukw check-links` names it, says why, and exits with status 1. -/
    criterion unreadable_file tested
      if "`kukw check-links` is run at the root of a project and a file that it reads cannot be read, or is not valid UTF-8"
      shall "print on standard error which file and why, print nothing on standard output, and exit with status 1"
    /-- `kukw check-links` exits with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing at all. -/
    criterion exit_status tested
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing here and nothing that `TRACE_003` states"
