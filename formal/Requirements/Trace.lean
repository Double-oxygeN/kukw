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
      shall "accept as a {spec_link} `formalizes` followed by an acceptance criterion `<ID>.<name>`, then `with` and one or more declarations of a Veil model separated by commas, inside that model, or `as`, a formula of Veil's linear temporal logic, `with` and one {temporal_property}, inside that model, or `as`, a proposition `<P>`, `with` and one theorem"
    /-- `formalizes <ID>.<name> with <decl>, …` links the declarations to the criterion. -/
    criterion links tested
      when "a spec declares `formalizes <ID>.<name> with <decl>, ...`"
      shall "link the declarations to the criterion `<ID>.<name>`"
    /-- A link that names a requirement instead of one of its criteria, names several declarations after `as`, states a formula in a namespace opened inside the model, or has another form is an error. -/
    criterion rejects_other_link tested
      if "a {spec_link} names a requirement instead of one of its criteria, names more than one declaration after `as`, states a formula of Veil's linear temporal logic in a namespace opened inside the Veil model, or has a form that neither this requirement nor `TRACE_006` accepts"
      shall "report an error"
    /-- A link to a criterion or a declaration that does not exist is an error, also when the ID before the name of the criterion is withdrawn. -/
    criterion unresolved tested
      if "the criterion or a declaration that a {spec_link} names does not exist, also when the ID before the name of the criterion is {withdrawn}"
      shall "report an error"
    /-- A link to a criterion of a declaration that is neither a theorem nor a declaration of a Veil model linked inside that model, such as a definition, is an error. -/
    criterion rejects_definition tested
      if "a {spec_link} to a criterion names a declaration that is neither a theorem nor a declaration of a Veil model linked inside that model, such as a definition, or a {veil_property} or a {temporal_property} linked outside its model"
      shall "report an error"
    /-- The proposition after `as` must be the type of the theorem, unfolding only reducible definitions and the functions that Lean makes for `match`; otherwise the link is an error. -/
    criterion proposition_checked tested
      if "a {spec_link} states as a proposition `<P>` that is not the type of the theorem after `with`, unfolding only reducible definitions, such as `>` for `<`, and the functions that Lean makes for `match`, so that a proposition that holds only once a definition is computed does not match"
      shall "report an error"
    /-- A link to a theorem without `as`, or a link with `as` and a proposition to a declaration that is not a theorem, is an error. -/
    criterion proposition_needed tested
      if "a {spec_link} to a theorem has no `as`, or a {spec_link} with `as` and a proposition names a declaration that is not a theorem, such as a {veil_property}"
      shall "report an error"
    /-- The formula after `as` must be the one of the temporal property, as Veil reads both, unfolding only reducible definitions; otherwise the link is an error. -/
    criterion formula_checked tested
      if "a {spec_link} states after `as` a formula that is not that of the {temporal_property} after `with`, as Veil defines both, unfolding only reducible definitions, or names after `with` a declaration that is not a {temporal_property}"
      shall "report an error"
    /-- At `proved`, a property of a Veil model is linked with a formula, and below `proved` without one; otherwise the link is an error. -/
    criterion formula_needed tested
      if "a {spec_link} to a criterion whose decided {verification_level} is `proved` names a {veil_property} or a {temporal_property} without `as`, or a {spec_link} to a criterion whose decided {verification_level} is below `proved` states a formula after `as`"
      shall "report an error"
    /-- A temporal property is linked with its formula only when its proof exists: the theorem that Veil states for it, and those that it states for the verification conditions of its model. -/
    criterion formula_proved tested
      if "a {spec_link} states the formula of a {temporal_property} for which `prove_temporal_by` has added no theorem with the statement that Veil gives it, or a verification condition of its model for which there is no theorem with the statement that Veil gives it, such as when `#gen_theorems` has not run"
      shall "report an error"
    /-- Veil adds the state where a model uses a ghost relation, and something else with the name of a component could take its place. -/
    criterion ghost_state tested
      if "a declaration gives a ghost relation or a property of a Veil model another state than that of the model, or, in a command of Lean, a value for a parameter of the model that is no type"
      shall "report an error"
    /-- A variable and something else of the same name could hide each other. -/
    criterion variable_names tested
      if "a variable in a Veil model, outside proofs and commands of Lean, has the name of a component of the state, of a parameter of the model or of a variable that Veil binds"
      shall "report an error"
    /-- Veil binds variables such as `leader'` for a component `leader`. A model without `#gen_spec` is not finished, and Veil proves and checks nothing about it. -/
    criterion component_names tested
      if "a component of the state or a parameter of a Veil model that has a `#gen_spec` has the name of a variable that Veil binds for another component"
      shall "report an error"
    /-- Veil writes the parameter and the definition by the same name. -/
    criterion parameter_names tested
      if "a {spec_link} states the formula of a {temporal_property}, and the model has a parameter with the name of a definition that Veil names where the parameter is seen"
      shall "report an error"
    /-- Veil forgets what is declared in an inner scope, such as a `section`, when the scope ends. -/
    criterion no_lost_declaration tested
      if "a {spec_link} states the formula of a {temporal_property}, and the model has an action, a `transition` or its `#gen_spec` in an inner scope"
      shall "report an error"
    /-- For a `program`, Veil writes the declarations of the model itself, and they can say something else than the source seems to say. The plain commands that `#desugar_program` prints take its place. -/
    criterion no_program tested
      if "a {spec_link} states the formula of a {temporal_property} of a Veil model that has a `program`, with which Veil describes a system by the program that its nodes run"
      shall "report an error"
    /-- `prove_progress_by`, inside a Veil model, proves that every state that satisfies the invariants has a next one. -/
    criterion accepts_progress tested
      shall "accept inside a Veil model, after `#gen_spec`, `prove_progress_by` followed by a proof that every state of the model that satisfies its assumptions and its invariants has a next state, as Veil defines them"
    /-- A formula speaks of infinite runs only, so a temporal property is linked with its formula only when every state of its model is proved to have a next one. -/
    criterion progress_needed tested
      if "a {spec_link} states the formula of a {temporal_property} of a Veil model in which no `prove_progress_by` before the {spec_link} has proved that every state has a next one"
      shall "report an error"
    /-- Veil assumes a trusted invariant without a proof, so a temporal property of a model that has one is not linked with its formula. -/
    criterion no_trusted_invariant tested
      if "a {spec_link} states the formula of a {temporal_property} of a Veil model that has a trusted invariant"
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
      while "the decided {verification_level} of a criterion is `proved`"
      when "`kukw check-axioms` checks a {linked_temporal_property} of the criterion"
      shall "take as the proof of the property the theorem that `prove_temporal_by` adds for it, the theorem that `prove_progress_by` adds for its model, and every verification condition that Veil generates for the model, except the alternatives that it does not prove: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`"
    /-- For a criterion to be proved, `kukw check-axioms` fails and names the theorem when a theorem of the proof of a linked temporal property is missing, or when its model has no verification conditions. -/
    criterion missing_proof proved
      while "the decided {verification_level} of a criterion is `proved`"
      if "a theorem of the proof of a {linked_temporal_property} of the criterion does not exist, or its model has no verification conditions"
      shall "fail the check of `kukw check-axioms`, naming the missing theorem"
    /-- For a criterion to be proved, a linked theorem, or a theorem of the proof of a linked temporal property, that depends on `sorryAx` fails the check of `kukw check-axioms`. -/
    criterion sorry_found proved
      while "the decided {verification_level} of a criterion is `proved`"
      if "a theorem linked to the criterion, or a theorem of the proof of a {linked_temporal_property} of the criterion, depends on `sorryAx`"
      shall "fail the check of `kukw check-axioms`"
    /-- For a criterion below `proved`, proofs that depend on `sorryAx` do not fail the check of `kukw check-axioms`. -/
    criterion below_proved proved
      while "the decided {verification_level} of a criterion is below `proved`"
      shall "not fail the check of `kukw check-axioms` because a theorem linked to the criterion, or one that proves a {linked_property} of the criterion, depends on `sorryAx`"
    /-- The report of `kukw check-axioms` names each temporal property linked to a criterion to be proved, with the number of theorems of its proof. -/
    criterion report tested
      when "`kukw check-axioms` is run"
      shall "name in its report each {linked_temporal_property} of a criterion whose decided {verification_level} is `proved`, with the number of theorems of its proof"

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
      shall "report as linked by no spec exactly the criteria whose decided {verification_level} is `proved`, of every declared requirement, that no `formalizes` links to"
    /-- `kukw check-links` reports exactly the criteria at `modelChecked` to which no property of a Veil model is linked inside its model. -/
    criterion no_property proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as model checked by no property exactly the criteria whose decided {verification_level} is `modelChecked`, of every declared requirement, that have no {linked_property}"
    /-- `kukw check-links` reports each link to a criterion at `modelChecked` of a declaration that is not a declaration of a Veil model, linked inside that model. -/
    criterion outside_model proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided {verification_level} is `modelChecked` a declaration that is not a declaration of a Veil model linked inside that model, such as a theorem"
      shall "report the {spec_link}, with the criterion and the declaration"
    /-- `kukw check-links` reports each link to a criterion at `proved` of a declaration that is neither a theorem nor a temporal property of a Veil model linked inside its model with its formula. -/
    criterion not_proof proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided {verification_level} is `proved` a declaration that is neither a theorem nor a {linked_temporal_property} of the criterion, such as an action or a {veil_property}"
      shall "report the {spec_link}, with the criterion and the declaration"
    /-- `kukw check-links` reports each link to a criterion at `proved` of a theorem about the runs of a Veil model, whose proof may rest on invariants that nothing proves. -/
    criterion model_theorem proved
      if "`kukw check-links` is run at the root of a project and a spec links to a criterion whose decided {verification_level} is `proved` a theorem about the runs of a Veil model, as `about_model` states, such as the theorem of `prove_temporal_by`"
      shall "report the {spec_link}, with the criterion and the declaration"
    /-- A theorem is about the runs of a Veil model when its proposition uses, however deep, what Veil assembles of the initial states, the transitions or the invariants of a model. -/
    criterion about_model tested
      when "`kukw check-links` finds whether a theorem that a {spec_link} names is about the runs of a Veil model"
      shall "take it as such exactly when its proposition uses, directly or through definitions, what Veil assembles of the initial states, the transitions or the invariants of a Veil model"
    /-- The report of `kukw check-links` names each criterion and each link that this requirement states, and counts the criteria whose links it checked. -/
    criterion report tested
      when "`kukw check-links` is run at the root of a project"
      shall "name in its report each criterion that this requirement states, each {spec_link} that it states, with its criterion, its declaration and what is wrong with it, and the numbers of criteria whose decided {verification_level} is `proved` and `modelChecked` that it checked"
    /-- `kukw check-links` exits with status 1 when it reports anything that this requirement, `TRACE_005`, `TRACE_007` or `TRACE_008` states, and with status 0 otherwise. -/
    criterion exit_status tested
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports a criterion as linked by no spec or as model checked by no property, a {spec_link} that the level of its criterion does not allow, or anything that `TRACE_005`, `TRACE_007` or `TRACE_008` states, and with status 0 otherwise"

/--
Kukw shall read a `kukw:` trace link comment of the implementation or the tests
into the kind of the link, the acceptance criteria that a test names, and the
spec declarations that the code follows or the test checks. It shall read
`kukw: end`, which links nothing, as the end of the ranges of links.
-/
requirement TRACE_004 where
  title := "Read trace link comments with spec declarations"
  acceptance
    /-- The text of a line comment that starts with `kukw:`, in any case and after leading whitespace, is a trace link. -/
    criterion marker proved
      shall "read as a {trace_link_comment} the text of a line comment, without the characters that start the comment, that starts with the marker `kukw:`, matched without regard to case, after leading whitespace"
    /-- Other text of a line comment is not a trace link, and is not an error. -/
    criterion not_a_link proved
      if "the text of a line comment does not start with the marker `kukw:` after leading whitespace"
      shall "not read it as a {trace_link_comment}, and report no error for it"
    /-- After the marker, `tests` stands before one or more acceptance criteria, separated by commas. -/
    criterion references proved
      shall "accept after the marker the kind `tests` followed by one or more acceptance criteria, such as `REQ_001.shows_next`, separated by commas"
    /-- The full Lean names of spec declarations, separated by commas, stand after the kind `follows`, or after the criteria of `tests`, a semicolon and `checks`. -/
    criterion spec_declarations proved
      shall "accept one or more full Lean names of spec declarations separated by commas, each written as identifiers separated by dots without `«»`, such as `RequirementIdText.lt_nextNumber`, after the marker and the kind `follows`, and after the acceptance criteria of `tests`, a semicolon and `checks`"
    /-- After the marker, `end` stands alone. It ends the ranges of links, and links nothing. -/
    criterion range_end proved
      shall "accept after the marker the word `end` alone, without a reference and without a spec declaration"
    /-- A trace link is read into its kind, its references and its spec declarations, in the order written. -/
    criterion read proved
      when "Kukw reads a {trace_link_comment}"
      shall "read it into its kind, its references and its spec declarations, in the order written"
    /-- A trace link of another form, such as a test that names a requirement alone, is read into an error. -/
    criterion malformed proved
      if "the text after the marker of a {trace_link_comment} does not have the form that it accepts, such as an unknown kind, `end` followed by anything else, no declaration after `follows` or `checks`, a semicolon after the declarations of `follows`, no reference after `tests`, one that is not an acceptance criterion, such as the requirement `REQ_001` alone, or `follows` after the semicolon of `tests`"
      shall "read the {trace_link_comment} into an error"
    /-- The error of a trace link of another form says what is wrong. -/
    criterion malformed_message tested
      if "the text after the marker of a {trace_link_comment} does not have the form that it accepts, such as an unknown kind, `end` followed by anything else, no declaration after `follows` or `checks`, a semicolon after the declarations of `follows`, no reference after `tests`, one that is not an acceptance criterion, such as the requirement `REQ_001` alone, or `follows` after the semicolon of `tests`"
      shall "say in the error what is wrong"

/--
Kukw shall check the `kukw:` trace link comments of the implementation and the
tests of a project against its formal base. It shall report:

- every comment of a wrong form;
- every acceptance criterion that a test names and that is not declared, also
  when the ID before its name is withdrawn;
- every spec declaration that a comment names and that does not exist in the
  formal base, that `checks` names and that is not a proposition, or that
  `follows` names and that is neither linked to a term nor what a formalized
  criterion rests on, such as a definition or a type;
- every criterion whose decided verification level is `tested` that no comment
  of a test links to.
-/
requirement TRACE_005 where
  title := "Check the trace link comments of the implementation and the tests"
  acceptance
    /-- `kukw check-links` reads the trace link comments of the files that `code` names: the rest of each line that starts with the line comment of its file after leading whitespace, without lexing the file otherwise. -/
    criterion reads_comments tested
      when "`kukw check-links` is run at the root of a project"
      shall "read the files that the setting `code` of `kukw.config.toml` names, read in each every line whose text, after leading whitespace, starts with the line comment of the file, read the rest of such a line as a {trace_link_comment}, and not lex the file otherwise, so that text in a string or in a block comment is read only if it is on such a line"
    /-- `kukw check-links` reports each trace link comment of a wrong form, with its error. -/
    criterion malformed proved
      if "`kukw check-links` is run at the root of a project and reads a {trace_link_comment} into an error"
      shall "report the comment with that error"
    /-- `kukw check-links` reports each acceptance criterion after `tests` that is not declared, as withdrawn when the ID before its name is withdrawn. -/
    criterion criterion_resolved proved
      if "`kukw check-links` is run at the root of a project and an acceptance criterion after `tests` is not a declared criterion of a declared requirement"
      shall "report it, as withdrawn when the ID before its name is withdrawn"
    /-- `kukw check-links` reports each name after `follows` or `checks` that is not a declaration of the formal base. -/
    criterion declaration_resolved proved
      if "`kukw check-links` is run at the root of a project and a name after `follows` or `checks` is not a declaration of a module of the {formal_base} that it reads, such as a declaration of Kukw or of another dependency of the {formal_base}"
      shall "report it"
    /-- `kukw check-links` reports each name after `checks` that is neither a theorem nor a property, a temporal property or a trusted invariant of a Veil model. -/
    criterion checks_proposition proved
      if "`kukw check-links` is run at the root of a project and a name after `checks` is a declaration of the {formal_base} that is neither a theorem, nor a {veil_property}, nor a {temporal_property}, nor a trusted invariant of a Veil model"
      shall "report it"
    /-- `kukw check-links` reports each name after `follows` that neither represents a term nor is one that a proposition lets code follow. -/
    criterion follows_linked proved
      if "`kukw check-links` is run at the root of a project, and a name after `follows` is a declaration of the {formal_base} that no {spec_link} links to a term, and that no {spec_link} to an acceptance criterion lets code follow, as `followed_declarations`, `followed_model` and `not_followed` state"
      shall "report it"
    /-- Code can follow what the propositions of a criterion are about: definitions and types, also a helper that only another definition uses. -/
    criterion followed_declarations tested
      when "a proposition formalizes an acceptance criterion"
      shall "let code follow the definitions and the types that the proposition names, directly or through other definitions and types of the {formal_base}"
    /-- Code can follow the actions and the state of a model whose property formalizes a criterion, and what else of a model is linked to a criterion. -/
    criterion followed_model tested
      when "declarations of a Veil model are linked to an acceptance criterion"
      shall "let code follow these declarations, except those that `not_followed` names, and, for a {linked_property} or a {linked_temporal_property}, the actions, the initializer, and the components of the state and the theory of its model"
    /-- A component of the state or the theory of a Veil model is named below the model, and not by the field that Veil makes of it. -/
    criterion component_name tested
      shall "name a component of the state or the theory of a Veil model, after `with` in a {spec_link} to a term, after `follows` and where it shows one, by the name of the model and the name of the component, such as `Warehouse.reserved_for`"
    /-- Code follows no claim, which a test checks, no part of a type, unless it represents a term, and nothing that only Veil names. -/
    criterion not_followed tested
      if "a name after `follows` is a theorem, a {veil_property}, a {temporal_property}, an assumption or a trusted invariant of a Veil model, a field or a constructor of a type, or what Veil makes for a Veil model and no spec writes, such as the structure of the state or the class of an `enum`"
      shall "not take it as a declaration that a {spec_link} to an acceptance criterion lets code follow"
    /-- `kukw check-links` reads the declarations of the modules of the formal base, and tells theorems, properties and other declarations apart. -/
    criterion reads_formal_base tested
      when "`kukw check-links` is run at the root of a project"
      shall "take as the declarations of the {formal_base} those that its own modules declare, a private one by its name without its module, and tell apart among them the theorems, each {veil_property} and each trusted invariant, each {temporal_property}, and the other declarations"
    /-- `kukw check-links` reports each criterion at `tested` that no well-formed `tests` comment names. -/
    criterion missing_test proved
      if "`kukw check-links` is run at the root of a project and no well-formed `tests` comment names a criterion whose decided {verification_level} is `tested`, of a declared requirement"
      shall "report the criterion"
    /-- `kukw check-links` reports nothing else from the comments, apart from what `TRACE_007` and `TRACE_008` state: not a missing test of a criterion that is not at `tested`, not a comment whose names all resolve, and not text that is not a trace link. -/
    criterion nothing_else proved
      when "`kukw check-links` is run at the root of a project"
      shall "report nothing else from the comments, apart from what `TRACE_007` and `TRACE_008` state: no criterion at `untested`, `modelChecked` or `proved` for lack of a test, no comment whose references and declarations all resolve, and whose names after `follows` are all ones that `follows_linked` does not report, and no text that is not read as a {trace_link_comment}"
    /-- The report of `kukw check-links` names the file and the line of each reported comment, and counts the comments and the criteria at `tested` that it checked. -/
    criterion report tested
      when "`kukw check-links` is run at the root of a project"
      shall "name in its report the file and the line of each {trace_link_comment} that it reports, the number of comments of this kind that it checked, whether it reports them or not, and the number of criteria at `tested` that it checked"
    /-- `kukw check-links` exits with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing at all. -/
    criterion exit_status tested
      when "`kukw check-links` is run at the root of a project"
      shall "exit with status 1 when it reports anything that this requirement states, and with status 0 when it reports nothing here and nothing that `TRACE_003`, `TRACE_007` or `TRACE_008` states"

/--
Kukw shall let a spec link to a term of the glossary the one declaration that
represents what the term names, of any kind but one that states a claim, so that every
spec and the implementation treat the term in the same way, and so that what
represents it is found from the term.
-/
requirement TRACE_006 where
  title := "Link each term of the glossary to one declaration of the specs"
  acceptance
    /-- A spec links a declaration to a term with `formalizes <term> with <declaration>`: a type, a predicate, a function, a field or a constructor, or, of a Veil model, an action, a ghost relation, a ghost function or a component of its state or theory. -/
    criterion accepts_link tested
      shall "accept as a {spec_link} to a term `formalizes` followed by the reference name of a term of the glossary, then `with` and the name of one declaration that the module of the {spec_link} declares: a type, a predicate, another function or definition, a field or a constructor of a type, or, of a Veil model, one of the actions, ghost relations, ghost functions, or components of the state or the theory"
    /-- `formalizes <term> with <declaration>` links the declaration to the term. -/
    criterion links tested
      when "a spec declares `formalizes <term> with <declaration>`"
      shall "link the declaration to the term `<term>`"
    /-- One identifier after `formalizes` names a term, never a criterion. -/
    criterion one_identifier tested
      when "a {spec_link} names after `formalizes` one identifier that does not have the form of the ID of a requirement"
      shall "take it as the reference name of a term, and not as a criterion, also where the namespace of a requirement is open"
    /-- A link to a term that states a proposition with `as`, names more than one declaration, or has another form, is an error. -/
    criterion rejects_other_link tested
      if "a {spec_link} to a term has `as`, names more than one declaration after `with`, or has another form"
      shall "report an error"
    /-- A link to a term or a declaration that does not exist is an error. -/
    criterion unresolved tested
      if "the term that a {spec_link} names is not declared in the glossary, or the spec does not import the glossary, or a declaration that the {spec_link} names does not exist"
      shall "report an error"
    /-- What states a claim represents no term, and is linked to a criterion instead. A predicate states none. -/
    criterion rejects_claim tested
      if "a {spec_link} to a term names a theorem or another declaration whose type is a proposition, or a {veil_property}, a {temporal_property}, an assumption or a trusted invariant of a Veil model"
      shall "report an error"
    /-- A declaration is linked in the module that declares it, so that what represents a term has a name in the specs, and so that the spec that defines it says what it is for. -/
    criterion rejects_outside tested
      if "a {spec_link} to a term names a declaration of another module, such as a type of Lean, of the implementation or of another spec"
      shall "report an error"
    /-- A trace link comment cannot name a declaration whose name needs `«»`, so no implementation could follow it, and a link of it to a term is an error. -/
    criterion rejects_name tested
      if "a {spec_link} to a term names a declaration whose full name has a part that is no identifier without `«»`, such as a name with a space or with a digit at its start"
      shall "report an error"
    /-- A value of an `enum` of a Veil model has only a name that Veil makes, which no spec writes, so a link of it to a term is an error that says to give it a name in the model. -/
    criterion rejects_enum_value tested
      if "a {spec_link} to a term names a value of an `enum` of a Veil model"
      shall "report an error that says how to give the value a name in the model, such as with a `ghost relation`, which can be linked"
    /-- One declaration represents a term, so a second link to a term is an error where the first one is seen, also when it names the same declaration. `TRACE_007` states what is reported for the others. -/
    criterion rejects_second_link tested
      if "a {spec_link} names a term to which another {spec_link} in the same module, or in a module that it imports, directly or through the `public import` of other modules, already links a declaration"
      shall "report an error that names the declaration that is already linked"
    /-- A declaration represents one term, because code names only the declaration, so a link of it to a second term is an error. -/
    criterion rejects_shared tested
      if "a {spec_link} to a term names a declaration that another {spec_link} in the same module already links to another term"
      shall "report an error that names the other term"

/--
Kukw shall report what the implementation of a project leaves out: every
formalized acceptance criterion of whose predicates, functions and actions no
implementation follows one, and every declaration of a spec that is linked to a term and that no
implementation follows. It shall also report every term that no acceptance
criterion refers to, every term to which the specs link more than once, and every
term that a criterion to be formalized refers to and that no declaration represents, or
whose declaration none of the propositions that formalize the criterion uses. A criterion that is
not formalized needs no link of the implementation: its tests run the code.
-/
requirement TRACE_007 where
  title := "Report criteria and terms whose links are missing, repeated or not used"
  acceptance
    /-- `kukw check-links` reports exactly the formalized criteria at `modelChecked` or `proved` of whose predicates, functions and actions no well-formed `follows` comment names one. A criterion without a proposition is reported by `TRACE_003` instead. -/
    criterion missing_implementation proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as not implemented exactly the acceptance criteria of the declared requirements whose decided {verification_level} is `modelChecked` or `proved`, that a proposition formalizes, and for which no well-formed `follows` comment names a declaration that `shows_implementation` gives"
    /-- The words of a proposition are the declarations of the formal base that its text writes. What only Lean or Veil adds to it is none, and neither is a claim, such as a theorem that it applies. A field or a constructor is a word itself only when it represents a term. -/
    criterion written_words tested
      when "Kukw finds the words of a proposition that formalizes an acceptance criterion"
      shall "take the declarations of the {formal_base} that the proposition names and that its text writes as an identifier or with a notation, a field or a constructor that represents no term as its type, and one that represents a term as itself, where the proposition needs to name only its type, and, for a {linked_property} or a {linked_temporal_property}, the actions, the ghost relations, the ghost functions, and the components of the state and the theory of its model that its text writes, but nothing that `TRACE_005.not_followed` names, unless it represents a term"
    /-- Code that follows a predicate, a function or an action shows that a criterion is implemented. A type or a record of the state does not. A proposition that writes no action of its model, such as an invariant, rests on all of them. -/
    criterion shows_implementation tested
      when "`kukw check-links` finds the declarations that show that an acceptance criterion is implemented"
      shall "take among the words of its propositions the predicates, the functions and the actions, and, for a {linked_property} or a {linked_temporal_property} that writes no action, every action of its model"
    /-- `kukw check-links` reports exactly the declarations linked to a term that no well-formed `follows` comment names. A term without a declaration needs no implementation that follows it. -/
    criterion unfollowed_declaration proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as not followed exactly the declarations that a {spec_link} links to a term and that no well-formed `follows` comment names, each with its term"
    /-- `kukw check-links` reports exactly the terms that no criterion refers to, directly or through the definitions of other terms. -/
    criterion unreferenced_term proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as not referred to exactly the terms of the glossary that no acceptance criterion of a declared requirement refers to, directly or through the definitions of other terms"
    /-- `kukw check-links` reports exactly the terms to which the specs link more than once, which a build does not find when no module sees both links. -/
    criterion several_declarations proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as linked more than once exactly the terms of the glossary to which more than one {spec_link} links, each with the declarations that are linked to it"
    /-- `kukw check-links` reports exactly the terms that a criterion at `modelChecked` or `proved` refers to itself and to which no spec links a declaration. A term that only the definition of another term refers to is not reported. -/
    criterion unrepresented_term proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as represented by no declaration exactly the terms of the glossary to which no {spec_link} links a declaration and to which an acceptance criterion of a declared requirement whose decided {verification_level} is `modelChecked` or `proved` refers in its own text, each with these criteria"
    /-- `kukw check-links` reports exactly the pairs of a criterion at `modelChecked` or `proved` and a term of its own text whose declaration none of its propositions uses. A criterion without a proposition, and a term without a declaration, are reported by `TRACE_003` and `unrepresented_term` instead. -/
    criterion unused_declaration proved
      when "`kukw check-links` is run at the root of a project"
      shall "report as not used in a proposition exactly the terms of the glossary to which a {spec_link} links a declaration and to which an acceptance criterion of a declared requirement whose decided {verification_level} is `modelChecked` or `proved` refers in its own text, when a proposition formalizes the criterion and none of its propositions uses a declaration that is linked to the term, each with the criterion"
    /-- The report of a term that is not used says that the criterion may speak of another concept. -/
    criterion unused_hint tested
      when "`kukw check-links` reports a term whose declaration no proposition of a criterion uses"
      shall "say in the report that the criterion may speak of another concept, which needs a term of its own"
    /-- A proposition uses a declaration when it names it, writes it as a field or a constructor of a type that it names, or names a declaration in whose own type it occurs, such as a field of a structure or a function. What only the definition of a declaration contains, or another field of a structure, is not a use, and neither is what an action of a Veil model contains, or a component of its state that the proposition does not name. -/
    criterion declaration_use tested
      when "`kukw check-links` finds whether a proposition uses a declaration"
      shall "take as the propositions of a criterion at `proved` what the links to it state after `as`, and as those of a criterion at `modelChecked` the expression of each {linked_property}, and take a declaration as used by a proposition when the proposition names it, or writes it as a field or a constructor of a type that it names, also where Lean does not keep it, such as a field of a structure that is written in braces, or names a declaration in whose own type it occurs, such as a field of a structure, a constructor or a function, and when it is an action or a component of the state or the theory of a Veil model only when the text of the proposition writes it, but not when it occurs only in the definition of a declaration that the proposition names, in a field of a structure that the proposition does not name, in an action of a Veil model, or in a component of its state that the proposition does not name"
    /-- The report of `kukw check-links` names what this requirement states, each criterion that is not implemented with its level, and counts the criteria and the terms whose implementation it checked. -/
    criterion report tested
      when "`kukw check-links` is run at the root of a project"
      shall "name in its report each acceptance criterion, each term and each declaration that this requirement states, with the decided {verification_level} of each criterion that is not implemented, and the numbers of acceptance criteria whose decided {verification_level} is `modelChecked` or `proved` and of terms to which a {spec_link} links a declaration, whose implementation it checked"

/--
Kukw shall find the lines of code that each `kukw:` trace link comment of the
implementation or the tests covers, from the comments and their indentation
alone, so that they are found in the same way in every language. It shall report
a `kukw: end` that ends no such lines, and a link that covers no code.
-/
requirement TRACE_008 where
  title := "Find the range of code that a trace link comment covers"
  acceptance
    /-- The range of a comment, other than `kukw: end`, goes from the comment to the last line that is not blank before the next `kukw:` comment, of any form, with the same or a lesser indentation, or in the rest of the file. A comment with a deeper indentation does not end it. -/
    criterion range proved
      when "a `kukw` command reads the files of the implementation and the tests"
      shall "take as the {link_range} of each {trace_link_comment} that is not `kukw: end` the lines from the comment to the last line with a character other than whitespace before the next {trace_link_comment} of the file, of any form, that has the same or a lesser indentation, or to the last such line of the file when there is no such comment"
    /-- The indentation of a comment is the number of whitespace characters before it. A tab counts as one. -/
    criterion indentation proved
      when "a `kukw` command reads the files of the implementation and the tests"
      shall "take as the indentation of a {trace_link_comment} the number of whitespace characters before the characters that start the line comment, where a tab counts as one character"
    /-- `kukw check-links` reports each `kukw: end` that ends the range of no comment before it. -/
    criterion useless_end proved
      if "`kukw check-links` is run at the root of a project, and a {trace_link_comment} is `kukw: end` and, for each comment of this kind before it in its file that is not `kukw: end`, it has a deeper indentation, or another one between the two has the same or a lesser indentation than the first"
      shall "report the `kukw: end`"
    /-- `kukw check-links` reports each well-formed link whose range has no code, such as the first of two comments directly above one declaration, or a comment at the end of a file. -/
    criterion no_code proved
      if "`kukw check-links` is run at the root of a project, and in the {link_range} of a well-formed {trace_link_comment} other than `kukw: end`, every line is a {trace_link_comment} or has only whitespace"
      shall "report the comment"
    /-- `kukw check-links` names the file and the line of each comment that it reports for its range. -/
    criterion report tested
      when "`kukw check-links` is run at the root of a project"
      shall "name in its report the file and the line of each {trace_link_comment} that this requirement states, and what is wrong with it"
