module

public import Kukw.Requirement

/-!
# Requirements: checks

The requirements on what the `kukw` commands check in the formal base of a
project, and how they report it.
-/

/-- Checks: what the `kukw` commands check in the formal base of a project, and how they report it. -/
requirement_area CHECK

/--
Kukw shall check, with `kukw check-axioms` run at the root of a project, that no
declaration of the formal base of the project depends on an axiom other than
Lean's standard ones and `sorryAx`.
-/
requirement CHECK_001 where
  title := "Check the axioms of the formal base at the root of a project"
  formalLevel := .proved
  acceptance
    /-- `kukw check-axioms`, run at the root of a project, reads the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and does not build them. -/
    criterion run_at_root tested "where it is run and when it reads the build are at the boundary of the spec"
    /-- `kukw check-axioms` takes no arguments. With an argument, it prints its usage on standard error, prints nothing on standard output, and exits with status 1. -/
    criterion no_arguments tested "the command line is at the boundary of the spec"
    /-- It checks exactly the declarations of the modules of the formal base that it reads: `Requirements`, `Specs`, and the modules whose names start with `Requirements.` or `Specs.`; not those of Kukw, Veil or other dependencies. -/
    criterion checked_declarations formalized
    /-- A checked declaration may depend on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and on `sorryAx`; for every other axiom that a checked declaration depends on, such as an axiom that `native_decide` adds, or an `axiom` of the project, it reports a checked declaration with that axiom, as `own_axioms` states. -/
    criterion allowed_axioms formalized
    /-- A declaration is reported only for the axioms that it brings in itself, not for those that it depends on only through another checked declaration. -/
    criterion own_axioms formalized
    /-- The report says how many declarations it checked, names each reported declaration with its axioms, and ends with `No problems found.` when it finds no problem. -/
    criterion report tested "the report is output, at the boundary of the spec"
    /-- It exits with status 1 when it reports a declaration, or a requirement to be proved as `TRACE_002` states, and with status 0 otherwise. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
    /-- If a module that it reads, the root module `Requirements`, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import, has no build in that directory, such as before the first `lake build`, it prints on standard error only that the formal base is not built and that it is built with `lake build` in its directory, prints nothing on standard output, and exits with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the spec"
    /-- If a module that it reads was last built with another Lean version than `kukw`, it prints on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, prints nothing on standard output, and exits with status 1. -/
    criterion lean_version tested "the output and the exit status are at the boundary of the spec"
    /-- If the directory of the formal base has no file `Specs.lean`, it reads only the modules that the root module `Requirements` imports. -/
    criterion without_specs tested "which modules it reads is at the boundary of the spec"
