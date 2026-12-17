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
    /-- `kukw check-axioms` reads the requirements and the specs that the root modules `Requirements` and `Specs` import, as they were last built, without building them. -/
    criterion run_at_root tested "when it reads the build is at the boundary of the spec"
      when "`kukw check-axioms` is run at the root of a project, without arguments"
      shall "read the requirements and the specs of the modules that the root modules `Requirements` and `Specs` of the formal base import, in its directory, as they were last built, and not build them"
    /-- `kukw check-axioms` takes no arguments: given one, it prints its usage and exits with status 1. -/
    criterion no_arguments tested "the command line is at the boundary of the spec"
      if "`kukw check-axioms` is run with an argument"
      shall "print its usage on standard error, print nothing on standard output, and exit with status 1"
    /-- `kukw check-axioms` checks exactly the declarations of the modules of the formal base, not those of Kukw, Veil or other dependencies. -/
    criterion checked_declarations formalized
      when "`kukw check-axioms` is run at the root of a project, without arguments"
      shall "check exactly the declarations of the modules of the formal base that it reads, `Requirements`, `Specs`, and the modules whose names start with `Requirements.` or `Specs.`, and not those of Kukw, Veil or other dependencies"
    /-- `kukw check-axioms` reports each axiom other than Lean's standard ones and `sorryAx` that a checked declaration depends on, such as one that `native_decide` adds. -/
    criterion allowed_axioms formalized
      when "`kukw check-axioms` is run at the root of a project, without arguments"
      shall "report, for every axiom other than Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and `sorryAx` that a checked declaration depends on, such as an axiom that `native_decide` adds or an `axiom` of the project, a checked declaration with that axiom, and report no declaration for the standard axioms or `sorryAx`"
    /-- `kukw check-axioms` reports a declaration only for the axioms that it brings in itself, not for those that come from another checked declaration. -/
    criterion own_axioms formalized
      if "`kukw check-axioms` is run at the root of a project and a checked declaration depends on an axiom only through another checked declaration"
      shall "not report it for that axiom"
    /-- The report of `kukw check-axioms` counts the checked declarations, names each reported one with its axioms, and ends with `No problems found.` when there is no problem. -/
    criterion report tested "the report is output, at the boundary of the spec"
      when "`kukw check-axioms` is run at the root of a project, without arguments"
      shall "say in its report how many declarations it checked, name each reported declaration with its axioms, and end with `No problems found.` when it finds no problem"
    /-- Run without arguments, `kukw check-axioms` exits with status 1 when it reports a declaration or a requirement to be proved, and with status 0 otherwise. -/
    criterion exit_status tested "the exit status is at the boundary of the spec"
      when "`kukw check-axioms` is run at the root of a project, without arguments"
      shall "exit with status 1 when it reports a declaration, or a requirement to be proved as `TRACE_002` states, and with status 0 otherwise"
    /-- Without `Specs.lean`, `kukw check-axioms` reads only the modules of the requirements. -/
    criterion without_specs tested "which modules it reads is at the boundary of the spec"
      while "the directory of the formal base has no file `Specs.lean`"
      when "`kukw check-axioms` is run at the root of a project, without arguments"
      shall "read only the modules that the root module `Requirements` imports"
    /-- Before the formal base is built, `kukw check-axioms` says only that it is not built and that `lake build` in its directory builds it, and exits with status 1. -/
    criterion not_built tested "the output and the exit status are at the boundary of the spec"
      if "`kukw check-axioms` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import has no build in the directory of the formal base, such as before the first `lake build`"
      shall "print on standard error only that the formal base is not built and that it is built with `lake build` in its directory, print nothing on standard output, and exit with status 1"
    /-- If the formal base was last built with another Lean version than `kukw`, `kukw check-axioms` names both versions, says that they must match, and exits with status 1. -/
    criterion lean_version tested "the output and the exit status are at the boundary of the spec"
      if "`kukw check-axioms` is run and the root module `Requirements` of the formal base, the root module `Specs` when `Specs.lean` exists in the directory of the formal base, or a module that they import was last built with another Lean version than `kukw`"
      shall "print on standard error the Lean version of `kukw` and the one that the module was built with, and that they must match, print nothing on standard output, and exit with status 1"
