---
status: accepted
date: 2026-12-16
---

# Read the modules that the root modules of the formal base import

## Context and Problem Statement

The `kukw` commands that read the formal base, such as `kukw next-id`, `kukw check-links` and `kukw check-axioms`, read its requirements and specs as they were last built.
Building the formal base builds every module in the directories of its libraries, also one that the root module of the library does not import yet.
Which modules of the formal base does a `kukw` command read?

## Decision Drivers

* Every `kukw` command that reads the formal base is run the same way: at the root of the project, without naming modules.
* A project does not list its modules for a command.
* What a command reads is what the project imports, so that a module is read as soon as the project uses it.

## Considered Options

* The modules that the root modules `Requirements` and `Specs` import
* Every module in the directories of the libraries of the formal base
* The modules named on the command line

## Decision Outcome

Chosen option: "The modules that the root modules `Requirements` and `Specs` import", because a project then lists nothing, and every command reads the same modules.
What each command reads is stated by `REQ_001`, `TRACE_003` and `CHECK_001`.

### Consequences

* Good, because a new module is read as soon as a root module imports it.
* Bad, because a module of the formal base that the root modules do not import is built, but not read by any command.

## Pros and Cons of the Options

### The modules that the root modules `Requirements` and `Specs` import

* Good, because the project lists nothing.
* Bad, because a module that is not imported is not read.

### Every module in the directories of the libraries of the formal base

* Good, because no module is missed.
* Bad, because the commands have to find and load the modules from the files, beside the imports that Lean already follows.

### The modules named on the command line

* Good, because the command reads exactly what it is told.
* Bad, because a project lists its modules, and a module that is not listed is not read.
