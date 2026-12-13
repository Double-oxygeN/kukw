---
status: accepted
date: 2026-12-13
---

# Reject a directory of the formal base reached through a symbolic link

## Context and Problem Statement

[Decision 0012](0012-call-requirements-and-specs-the-formal-base-and-set-its-directory-in-kukw-config-toml.md) keeps the directory of the formal base strictly below the root of the project: `formalDir` is a relative path, none of whose components is empty, `.` or `..`.
It states this "resolved without following symbolic links", and accepts as neutral that a symbolic link inside the project can still point outside it, which Kukw follows, as the file system does.

So a project whose `formal` is a symbolic link to a directory outside the project, or to the root itself, passes every check of Kukw.
Its formal base is then not carried with the project, or it is the package of the implementation of a project written in Lean, which decisions 0003 and 0012 keep apart.
The spec `FormalBaseDir` proved `PROJ_001.inside_root` only on a model of paths without symbolic links, so the proof looked like a guarantee that the real system did not give ([#87](https://github.com/Double-oxygeN/kukw/issues/87)).

How does Kukw keep the directory of the formal base inside the project when the file system has symbolic links?

## Decision Drivers

* The directory of the formal base stays inside the project, so that the project carries all of it with it, and apart from the implementation, as decision 0012 wants, also when the file system follows symbolic links.
* What a spec proves about the directory holds for the real file system, with as few assumptions at the boundary of the spec as possible.
* Kukw treats symbolic links the same way wherever it reads a project: it does not read the files of the implementation and the tests through them ([decision 0014](0014-name-the-files-of-the-implementation-and-the-tests-with-glob-patterns-in-kukw-config-toml.md)), and excludes the directory of the formal base from them by its path.
* The rules hold for every target project, in any language ([decision 0008](0008-word-the-v1-goal-for-every-target-project.md)).

## Considered Options

* Reject a directory of the formal base reached through a symbolic link
* Accept a symbolic link whose target stays below the root
* Follow symbolic links, as before

## Decision Outcome

Chosen option: "Reject a directory of the formal base reached through a symbolic link", because it is the simplest option that keeps the directory inside the project on the real file system, and it treats symbolic links as Kukw already does for the files of the implementation and the tests.

* Before it reads the formal base, every `kukw` command that reads it asks the file system, without following symbolic links, whether the directory of the formal base, or a directory between it and the root of the project, is a symbolic link. If one is, the command says which, and exits with status 1. This applies to the default `formal` too.
* Symbolic links above the root, in the path of the working directory, are not checked: the file system has already resolved the working directory.
* The files and directories inside the directory of the formal base are read by Lake, which Kukw does not control. Kukw does not check them, and the requirement says nothing about them.

This replaces part of decision 0012, which stays accepted for the rest: the directory of the formal base is strictly below the root of the project also when symbolic links are followed, and Kukw does not follow a symbolic link to it, instead of being below the root "resolved without following symbolic links", with a symbolic link that points outside the project followed as the file system does.

### Consequences

* Good, because neither a symbolic link outside the project nor one to its root can make Kukw read a formal base there.
* Good, because the spec `FormalBaseDir` proves `PROJ_001.inside_root` on a model of the file system with symbolic links. What remains at the boundary of the spec is that the file system resolves a path component by component, and that the project does not change while a command runs.
* Good, because the directory of the formal base that `PROJ_002` excludes from the files of the implementation and the tests is the directory that Kukw reads, since neither is reached through a symbolic link.
* Bad, because a project cannot reach its formal base through a symbolic link, even one that stays inside the project, such as `formal` linked to `spec/formal`. It sets `formalDir` to the directory instead.
* Bad, because a project whose `formal` is a symbolic link worked before, and now fails until the link is replaced by the directory or by `formalDir`.

### Confirmation

The spec `FormalBaseDir` proves, without an SMT solver, that a directory that Kukw accepts resolves strictly below the root, also when symbolic links are followed.
The tests of Kukw run its commands in fictional projects with symbolic links on the way to the directory of the formal base, to directories inside and outside the project, and check that each is rejected.

## Pros and Cons of the Options

### Reject a directory of the formal base reached through a symbolic link

* Good, because it needs only to ask whether each directory on the way is a symbolic link, without resolving any.
* Good, because it treats symbolic links as Kukw does for the files of the implementation and the tests.
* Bad, because it rejects symbolic links that would keep the formal base inside the project.

### Accept a symbolic link whose target stays below the root

Kukw resolves the directory and the root to their real paths, and rejects the directory when its real path is not strictly below the real path of the root.

* Good, because it allows every symbolic link that keeps the formal base inside the project.
* Bad, because the directory that Kukw reads is then not the path that `PROJ_002` excludes from the files of the implementation and the tests, so both would have to compare real paths.
* Bad, because the spec would have to model how real paths are found, and no use of such a link is known.

### Follow symbolic links, as before

* Good, because it needs no check.
* Bad, because the formal base can be outside the project or its root, which decision 0012 wants to rule out, while the spec seems to prove that it cannot.

## More Information

The rules above are the acceptance criteria `inside_root`, `no_symlink` and `symlink_rejected` of `PROJ_001`, clarified again in [#28](https://github.com/Double-oxygeN/kukw/issues/28) after [#87](https://github.com/Double-oxygeN/kukw/issues/87).
