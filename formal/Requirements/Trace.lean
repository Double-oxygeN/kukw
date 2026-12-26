module

public import Kukw.Requirement
public import Requirements.Glossary

/-!
# Requirements: trace links

The requirements on how the artifacts of a project link to its requirements,
their acceptance criteria, the terms of its glossary and the declarations of
its specs, and how Kukw reads and checks the links.
-/

/-- Trace links: how the artifacts of a project link to its requirements, their acceptance criteria, the terms of its glossary and the declarations of its specs, and how Kukw reads and checks the links. -/
requirement_area TRACE

/--
Kukw shall let a spec link to an individual acceptance criterion of a requirement
the declarations that formalize it, which are declarations of a Veil model and
theorems proved by hand. A link to such a theorem states the proposition that
formalizes the criterion, and a link from a criterion to be proved to a property
of a Veil model states it as a formula of Veil's linear temporal logic, with the
meaning and the proof that Veil gives it.
-/
requirement TRACE_001 where
  title := "Link specs to acceptance criteria"
  acceptance
    /-- A spec links declarations of a Veil model to a criterion, inside the model, with `formalizes <ID>.<name> with <decl>, …`, or one temporal property with its formula, `formalizes <ID>.<name> as <F> with <property>`, or one theorem with the proposition that it proves, `formalizes <ID>.<name> as <P> with <thm>`. -/
    criterion accepts_link tested
      shall "accept as a link of a spec `formalizes` followed by an acceptance criterion `<ID>.<name>`, then `with` and one or more declarations of a Veil model separated by commas, inside that model, or `as`, a formula of Veil's linear temporal logic, `with` and one {temporal_property}, inside that model, or `as`, a proposition `<P>`, `with` and one theorem"
    /-- `formalizes <ID>.<name> with <decl>, …` links the declarations to the criterion. -/
    criterion links tested
      when "a spec declares `formalizes <ID>.<name> with <decl>, ...`"
      shall "link the declarations to the criterion `<ID>.<name>`"
    /-- A link that names a requirement instead of one of its criteria, names several declarations after `as`, states a formula in a namespace opened inside the model, or has another form is an error. -/
    criterion rejects_other_link tested
      if "a link names a requirement instead of one of its criteria, names more than one declaration after `as`, states a formula of Veil's linear temporal logic in a namespace opened inside the Veil model, or has another form"
      shall "report an error"
    /-- A link to a criterion or a declaration that does not exist, or to a criterion of a withdrawn requirement, is an error. -/
    criterion unresolved tested
      if "the criterion or a declaration that a link names does not exist, or the requirement of the criterion is withdrawn"
      shall "report an error"
    /-- A link to a criterion of a declaration that is neither a theorem nor a declaration of a Veil model linked inside that model, such as a definition, is an error. -/
    criterion rejects_definition tested
      if "a link to a criterion names a declaration that is neither a theorem nor a declaration of a Veil model linked inside that model, such as a definition, or a {veil_property} or a {temporal_property} linked outside its model"
      shall "report an error"
    /-- The proposition after `as` must be the type of the theorem, unfolding only reducible definitions; otherwise the link is an error. -/
    criterion proposition_checked tested
      if "a link states as a proposition `<P>` that is not the type of the theorem after `with`, unfolding only reducible definitions, such as `>` for `<`, so that a proposition that holds only once a definition is computed does not match"
      shall "report an error"
    /-- A link to a theorem without `as`, or a link with `as` and a proposition to a declaration that is not a theorem, is an error. -/
    criterion proposition_needed tested
      if "a link to a theorem has no `as`, or a link with `as` and a proposition names a declaration that is not a theorem, such as a {veil_property}"
      shall "report an error"
    /-- The formula after `as` must be the one of the temporal property, as Veil reads both, unfolding only reducible definitions; otherwise the link is an error. -/
    criterion formula_checked tested
      if "a link states after `as` a formula that is not that of the {temporal_property} after `with`, as Veil defines both, unfolding only reducible definitions, or names after `with` a declaration that is not a {temporal_property}"
      shall "report an error"
    /-- At `proved`, a property of a Veil model is linked with a formula, and below `proved` without one; otherwise the link is an error. -/
    criterion formula_needed tested
      if "a link to a criterion whose decided verification level is `proved` names a {veil_property} or a {temporal_property} without `as`, or a link to a criterion whose decided verification level is below `proved` states a formula after `as`"
      shall "report an error"
    /-- A temporal property is linked with its formula only when its proof exists: the theorem that Veil states for it, and those that it states for the verification conditions of its model. -/
    criterion formula_proved tested
      if "a link states the formula of a {temporal_property} for which `prove_temporal_by` has added no theorem with the statement that Veil gives it, or a verification condition of its model for which there is no theorem with the statement that Veil gives it, such as when `#gen_theorems` has not run"
      shall "report an error"
    /-- Veil writes names into a model as text, so a declaration or a variable could take the place of what Veil means. -/
    criterion names_not_hidden tested
      if "Lean reads a name that Veil writes into a Veil model as something else than what Veil means"
      shall "report an error"
    /-- A variable and something else of the same name could hide each other. -/
    criterion variable_names tested
      if "a variable in a Veil model, outside proofs and declarations of Lean, has the name of a component of the state, of a parameter of the model or of a variable that Veil binds"
      shall "report an error"
    /-- Veil binds variables such as `leader'` for a component `leader`. -/
    criterion component_names tested
      if "a component of the state or a parameter of a Veil model has the name of a variable that Veil binds for another component"
      shall "report an error"
    /-- Veil writes the parameter and the definition by the same name. -/
    criterion parameter_names tested
      if "a link states the formula of a {temporal_property}, and the model has a parameter with the name of a definition that Veil names where the parameter is seen"
      shall "report an error"
    /-- Veil forgets what is declared in an inner scope, such as a `section`, when the scope ends. -/
    criterion no_lost_declaration tested
      if "a link states the formula of a {temporal_property}, and the model has an action, a `transition` or its `#gen_spec` in an inner scope"
      shall "report an error"
    /-- An error counts also when `#guard_msgs` drops it, or when the source corrects it later. -/
    criterion no_error tested
      if "a link states the formula of a {temporal_property}, and before it, the model has an error in a command up to `#gen_spec` other than a link, or in a later declaration, property or `#gen_state`"
      shall "report an error"
    /-- Nothing is proved about a declaration after the link. -/
    criterion nothing_after_link tested
      if "a declaration is added to a Veil model after a link that states the formula of a {temporal_property}"
      shall "report an error"
    /-- Veil does not go on with a model that is opened again, but mixes the two. -/
    criterion one_module tested
      if "a link states the formula of a {temporal_property}, and the source opens the model again with `veil module` after it has a state"
      shall "report an error"
    /-- For a `program`, Veil writes the declarations of the model itself, and they can say something else than the source seems to say, or be left out with an error of the `program`. A link to such a model is an error. The plain commands that `#desugar_program` prints take its place. -/
    criterion no_program tested
      if "a link states the formula of a {temporal_property} of a Veil model for which the source has, before or after the link, one of the commands `network`, `message`, `var` and `program`, with which Veil describes a system by the program that its nodes run"
      shall "report an error"
    /-- `prove_progress_by`, inside a Veil model, proves that every state that satisfies the invariants has a next one. -/
    criterion accepts_progress tested
      shall "accept inside a Veil model, after `#gen_spec`, `prove_progress_by` followed by a proof that every state of the model that satisfies its assumptions and its invariants has a next state, as Veil defines them"
    /-- A formula speaks of infinite runs only, so a temporal property is linked with its formula only when every state of its model is proved to have a next one. -/
    criterion progress_needed tested
      if "a link states the formula of a {temporal_property} of a Veil model in which no `prove_progress_by` before the link has proved that every state has a next one"
      shall "report an error"
    /-- Veil assumes a trusted invariant without a proof, so a temporal property of a model that has one is not linked with its formula. -/
    criterion no_trusted_invariant tested
      if "a link states the formula of a {temporal_property} of a Veil model that has a trusted invariant"
      shall "report an error"

/--
For an acceptance criterion whose decided verification level is `proved`, Kukw
shall take as the proof of a linked temporal property of a Veil model the theorem
of `prove_temporal_by`, the theorem of `prove_progress_by`, and every theorem that
`#gen_theorems` adds for the verification conditions of its model, and
`kukw check-axioms` shall fail when this proof or a linked theorem is missing or
depends on `sorryAx`.
-/
requirement TRACE_002 where
  title := "Find the proofs of a criterion to be proved"
  acceptance
    /-- For a criterion to be proved, the proof of a temporal property of a Veil model that is linked to it with its formula is the theorem that proves the property, the theorem that every state of the model has a next one, and every verification condition that Veil generates for the model, except the alternatives that Veil does not prove: for the initializer and every action, one for each property and invariant, and one for `doesNotThrow`. -/
    criterion veil_proof proved
      while "the decided verification level of a criterion is `proved`"
      when "`kukw check-axioms` checks a {linked_temporal_property} of the criterion"
      shall "take as the proof of the property the theorem that `prove_temporal_by` adds for it, the theorem that `prove_progress_by` adds for its model, and every verification condition that Veil generates for the model, except the alternatives that it does not prove: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`"
    /-- For a criterion to be proved, `kukw check-axioms` fails and names the theorem when a theorem of the proof of a linked temporal property is missing, or when its model has no verification conditions. -/
    criterion missing_proof proved
      while "the decided verification level of a criterion is `proved`"
      if "a theorem of the proof of a {linked_temporal_property} of the criterion does not exist, or its model has no verification conditions"
      shall "fail the check of `kukw check-axioms`, naming the missing theorem"
    /-- For a criterion to be proved, a linked theorem, or a theorem of the proof of a linked temporal property, that depends on `sorryAx` fails the check of `kukw check-axioms`. -/
    criterion sorry_found proved
      while "the decided verification level of a criterion is `proved`"
      if "a theorem linked to the criterion, or a theorem of the proof of a {linked_temporal_property} of the criterion, depends on `sorryAx`"
      shall "fail the check of `kukw check-axioms`"
    /-- For a criterion below `proved`, proofs that depend on `sorryAx` do not fail the check of `kukw check-axioms`. -/
    criterion below_proved proved
      while "the decided verification level of a criterion is below `proved`"
      shall "not fail the check of `kukw check-axioms` because a theorem linked to the criterion, or one that proves a {linked_property} of the criterion, depends on `sorryAx`"
    /-- The report of `kukw check-axioms` names each temporal property linked to a criterion to be proved, with the number of theorems of its proof. -/
    criterion report tested
      when "`kukw check-axioms` is run"
      shall "name in its report each {linked_temporal_property} of a criterion whose decided verification level is `proved`, with the number of theorems of its proof"

/--
Kukw shall report every acceptance criterion whose decided verification level
is `proved` that no `formalizes` links to, every criterion at `modelChecked`
to which no property of a Veil model is linked, and every link that the level
of its criterion does not allow.
-/
requirement TRACE_003 where
  title := "Report criteria to be formalized that no spec covers"
  acceptance
    /-- `kukw check-links` reads the requirements, and the specs when the formal base has any. -/
    criterion run_at_root tested
      when "`kukw check-links` is run at the root of a project"
      shall "read the {requirement_modules} and the {spec_modules}, and no other module"
    /-- `kukw check-links` reports exactly the criteria at `proved` that no `formalizes` links to. -/
    criterion reported proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as linked by no spec exactly the criteria whose decided verification level is `proved`, of every declared requirement, that no `formalizes` links to"
    /-- `kukw check-links` reports exactly the criteria at `modelChecked` to which no property of a Veil model is linked inside its model. -/
    criterion no_property proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as model checked by no property exactly the criteria whose decided verification level is `modelChecked`, of every declared requirement, that have no {linked_property}"
    /-- `kukw check-links` reports each link to a criterion at `modelChecked` of a declaration that is not a declaration of a Veil model, linked inside that model. -/
    criterion outside_model proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided verification level is `modelChecked` a declaration that is not a declaration of a Veil model linked inside that model, such as a theorem"
      shall "report the link, with the criterion and the declaration"
    /-- `kukw check-links` reports each link to a criterion at `proved` of a declaration that is neither a theorem nor a temporal property of a Veil model linked inside its model with its formula. -/
    criterion not_proof proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided verification level is `proved` a declaration that is neither a theorem nor a {linked_temporal_property} of the criterion, such as an action or a {veil_property}"
      shall "report the link, with the criterion and the declaration"
    /-- `kukw check-links` reports each link to a criterion at `proved` of a theorem about the runs of a Veil model, whose proof may rest on invariants that nothing proves. -/
    criterion model_theorem proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided verification level is `proved` a theorem whose proposition uses, directly or through definitions, what Veil assembles of the initial states, the transitions or the invariants of a Veil model, such as the theorem of `prove_temporal_by`"
      shall "report the link, with the criterion and the declaration"
    /-- `kukw check-links` exits with status 1 when it reports anything that this requirement or `TRACE_005` states, and with status 0 otherwise. -/
    criterion exit_status tested
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports a criterion as linked by no spec or as model checked by no property, a link that the level of its criterion does not allow, or anything that `TRACE_005` states, and with status 0 otherwise"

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
      if "`kukw check-links` is run at the root of a project and a requirement after `implements` is not declared in the {formal_base}"
      shall "report it, as withdrawn when it is withdrawn"
    /-- `kukw check-links` reports each reference after `tests` that is not a declared criterion, as withdrawn when its requirement is withdrawn. -/
    criterion criterion_resolved proved
      if "`kukw check-links` is run at the root of a project and a reference after `tests` is not a declared criterion of a declared requirement"
      shall "report it, as withdrawn when its requirement is withdrawn"
    /-- `kukw check-links` reports each name after `follows` or `checks` that is not a declaration of the formal base. -/
    criterion declaration_resolved proved
      if "`kukw check-links` is run at the root of a project and a name after `follows` or `checks` is not a declaration of a module of the {formal_base} that it reads, such as a declaration of Kukw or of another dependency of the {formal_base}"
      shall "report it"
    /-- `kukw check-links` reports each name after `checks` that is neither a theorem nor a property, a temporal property or a trusted invariant of a Veil model. -/
    criterion checks_proposition proved
      if "`kukw check-links` is run at the root of a project and a name after `checks` is a declaration of the {formal_base} that is neither a theorem, nor a {veil_property}, nor a {temporal_property}, nor a trusted invariant of a Veil model"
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
    /-- `kukw check-links` exits with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing at all. -/
    criterion exit_status tested
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing here and nothing that `TRACE_003` states"

/--
Kukw shall let a spec link to a term of the glossary the declarations that carry
its meaning, such as definitions, so that the definitions of several specs that
carry one term are found from the term.
-/
requirement TRACE_006 where
  title := "Link specs to the terms of the glossary"
  acceptance
    /-- A spec links declarations to a term with `formalizes <term> with <decl>, …`. -/
    criterion accepts_link tested
      shall "accept as a link of a spec to a term `formalizes` followed by the reference name of a term of the glossary, then `with` and one or more declarations separated by commas"
    /-- `formalizes <term> with <decl>, …` links the declarations to the term. -/
    criterion links tested
      when "a spec declares `formalizes <term> with <decl>, ...`"
      shall "link the declarations to the term `<term>`"
    /-- One identifier after `formalizes` names a term, never a criterion. -/
    criterion one_identifier tested
      when "a link names after `formalizes` one identifier that does not have the form of the ID of a requirement"
      shall "take it as the reference name of a term, and not as a criterion, also where the namespace of a requirement is open"
    /-- A link to a term that states a proposition with `as`, or has another form, is an error. -/
    criterion rejects_other_link tested
      if "a link to a term has `as` with a proposition, or has another form"
      shall "report an error"
    /-- A link to a term or a declaration that does not exist is an error. -/
    criterion unresolved tested
      if "the term that a link names is not declared in the glossary, or the spec does not import the glossary, or a declaration that the link names does not exist"
      shall "report an error"
    /-- A theorem, or a property, a temporal property or a trusted invariant of a Veil model, states a claim, so a link of it to a term is an error. -/
    criterion rejects_claim tested
      if "a link to a term names a theorem, a {veil_property}, a {temporal_property}, or a trusted invariant of a Veil model"
      shall "report an error"
