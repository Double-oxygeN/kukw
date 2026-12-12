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
    /-- `formalizes <ID>.<name> with <decl>, ...` links the declarations to the criterion. It is an error when the criterion or a declaration does not exist, or when the requirement is withdrawn. -/
    criterion criterion_resolved
    /-- `formalizes <ID> with ...`, which names a requirement instead of one of its criteria, is an error. -/
    criterion requirement_alone_rejected
    /-- `formalizes <criterion> as <P> with <thm>` is an error unless the type of the theorem `<thm>` is `<P>`, unfolding only reducible definitions, such as `>` for `<`: a proposition that holds only once a definition is computed is an error. One link states one proposition with one theorem; several propositions are written as several links. -/
    criterion proposition_checked
    /-- A link to a theorem without `as` is an error. A link to a property of a Veil model takes no `as`. -/
    criterion proposition_needed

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
    /-- The proof of a property of a Veil model, linked inside the model, is every verification condition that Veil generates for the model, except the alternatives that it does not prove: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`. -/
    criterion veil_proof formalized
    /-- When a theorem of this proof does not exist, such as when `#gen_theorems` is not run before the link, the check fails and names the theorem. A linked property without verification conditions, such as one linked before `#gen_spec`, fails the check. -/
    criterion missing_proof formalized
    /-- A link to a declaration that is neither a theorem nor a property of a Veil model linked inside the model, such as an action, a definition, or a property linked outside its model, fails the check. -/
    criterion not_proof formalized
    /-- The check fails when a theorem of a proof, or a linked theorem, depends on `sorryAx`. -/
    criterion sorry_found formalized
    /-- The proofs of a requirement below "proved" may depend on `sorryAx`. -/
    criterion below_proved formalized
    /-- The report names each linked property with the number of theorems of its proof. -/
    criterion report tested "the report is output, at the boundary of the spec"

/--
Kukw shall report every acceptance criterion marked as formalized that no
`formalizes` links to.
-/
requirement TRACE_003 where
  title := "Report criteria to be formalized that no spec links to"
  formalLevel := .proved
  acceptance
    /-- `kukw check-links`, run at the root of a project, reads the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and does not build them. -/
    criterion run_at_root tested "where it is run and when it reads the build are at the boundary of the spec"
    /-- As linked by no spec, it reports exactly the criteria marked `formalized`, of every declared requirement, that no `formalizes` links to. -/
    criterion reported formalized
    /-- It exits with status 1 when it reports a criterion here or anything under `TRACE_005`, and with status 0 otherwise. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
    /-- It does not report a criterion marked `tested` as linked by no spec; whether a test links to it is `TRACE_005.untested`. -/
    criterion tested_not_checked formalized
    /-- If a module that `kukw check-links` reads, the root module `Requirements`, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import, has no build in that directory, such as before the first `lake build`, `kukw check-links` prints on standard error only that the formal base is not built and that it is built with `lake build` in its directory, prints nothing on standard output, and exits with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the spec"
    /-- If a module that it reads was last built with another Lean version than `kukw`, it prints on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, prints nothing on standard output, and exits with status 1. -/
    criterion lean_version tested "the output and the exit status are at the boundary of the spec"
    /-- If the directory of the formal base has no file `Specs.lean`, such as in a project that has requirements and no specs yet, `kukw check-links` reads only the requirements of the modules that the root module `Requirements` imports, and reports every criterion marked `formalized` of them. -/
    criterion without_specs tested "which modules it reads is at the boundary of the spec"

/--
Kukw shall read a `kukw:` trace link comment of the implementation or the tests
into the kind of the link, the requirements or acceptance criteria it names,
and the spec declarations that it follows or checks.
-/
requirement TRACE_004 where
  title := "Read trace link comments with spec declarations"
  formalLevel := .none
  acceptance
    /-- The text of a line comment, without the characters that start the comment, is a trace link when it starts with the marker `kukw:`, matched without regard to case, after leading whitespace; other text is not a trace link and is not an error. -/
    criterion marker
    /-- After the marker come the kind `implements` or `tests` and one or more references separated by commas: `implements` names requirement IDs, such as `REQ_001`, and `tests` names acceptance criteria, such as `REQ_001.highest_plus_one`. -/
    criterion references
    /-- The references may be followed by a semicolon, then `follows` after `implements` or `checks` after `tests`, and one or more full Lean names of spec declarations separated by commas, each written as identifiers separated by dots without `«»`, such as `RequirementIdText.lt_nextNumber`. -/
    criterion spec_declarations
    /-- Kukw reads a trace link into its kind, its references and its spec declarations, in the order written. -/
    criterion read
    /-- A trace link that does not have this form is an error that says what is wrong, for example: an unknown kind, no reference, a reference that is not a requirement ID after `implements` or not a criterion after `tests`, `checks` after `implements` or `follows` after `tests`, or no declaration after `follows` or `checks`. -/
    criterion malformed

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
    /-- `kukw check-links` reads the files that the setting `code` of `kukw.config.toml` names (`PROJ_002`). In each file it reads every line whose text, after leading whitespace, starts with the line comment of the file. It reads the rest of such a line as a trace link comment, as `TRACE_004` describes. It does not lex the file otherwise, so text in a string or in a block comment is read only if it is on such a line. -/
    criterion reads_comments tested "which files it reads is at the boundary of the spec"
    /-- It reports every trace link comment that `TRACE_004` reads into an error, with that error. -/
    criterion malformed formalized
    /-- It reports every requirement after `implements` that is not declared in the formal base. If the requirement is withdrawn, it reports it as withdrawn. -/
    criterion requirement_resolved formalized
    /-- It reports every reference after `tests` that is not a declared criterion of a declared requirement. If the requirement is withdrawn, it reports it as withdrawn. -/
    criterion criterion_resolved formalized
    /-- It reports every name after `follows` or `checks` that is not a declaration of a module of the formal base that it reads. A declaration of Kukw or of another dependency of the formal base does not count. -/
    criterion declaration_resolved formalized
    /-- It reports every name after `checks` that is a declaration of the formal base but is neither a theorem nor a property of a Veil model. A property is recognized as `formalizes` recognizes it. -/
    criterion checks_proposition formalized
    /-- It reports every criterion marked `tested`, of every declared requirement, that no well-formed `tests` comment names. It does not report a criterion marked `formalized`, or one without a mark, for lack of a test. -/
    criterion untested formalized
    /-- It reports nothing else from the comments. In particular, a comment whose references and declarations all resolve is not reported, and neither is text that `TRACE_004` does not read as a trace link. -/
    criterion nothing_else formalized
    /-- The report names the file and the line of each comment that it reports, and the number of trace link comments and of criteria marked `tested` that it checked. -/
    criterion report tested "the report is output, at the boundary of the spec"
    /-- If the setting `code` is missing, it reads no files, says in the report that it read no comments because the setting is missing, and checks as if no comment existed. Every criterion marked `tested` is then reported. -/
    criterion not_configured tested "which files it reads is at the boundary of the spec"
    /-- If a file that it reads cannot be read, or is not valid UTF-8, it prints on standard error which file and why, prints nothing on standard output, and exits with status 1. -/
    criterion unreadable_file tested "the output and the exit status are at the boundary of the spec"
    /-- It exits with status 1 when it reports anything under this requirement, and with status 0 when it reports nothing here and nothing under `TRACE_003`. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
