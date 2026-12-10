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
    /-- It reports exactly the criteria marked `formalized`, of every declared requirement, that no `formalizes` links to. -/
    criterion reported formalized
    /-- It exits with status 1 when it reports a criterion, and with status 0 otherwise. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
    /-- It does not report criteria marked `tested`, which the links of tests cover. -/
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
