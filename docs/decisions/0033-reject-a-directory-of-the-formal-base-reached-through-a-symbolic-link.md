---
status: accepted
date: 2026-12-16
---

# Reject a directory of the formal base reached through a symbolic link

## Context and Problem Statement

The directory of the formal base is strictly below the root of the project: `formalDir` is a relative path, none of whose components is empty, `.` or `..`.
A symbolic link on the way to the directory, such as a `formal` that links to a directory outside the project or to the root itself, can still make the file system resolve it elsewhere.
The spec of the directory had proved that it is inside the root only on a model of paths without symbolic links, so the proof looked like a guarantee that the real system did not give.
How does Kukw keep the directory of the formal base inside the project when the file system has symbolic links?

## Decision Drivers

* The directory of the formal base stays inside the project and apart from the implementation, also when the file system follows symbolic links.
* What a spec proves about the directory holds for the real file system, with as few assumptions at the boundary of the spec as possible.
* Kukw treats symbolic links the same way wherever it reads a project: it does not read the files of the implementation and the tests through them, and excludes the directory of the formal base from them by its path.
* The rules hold for every target project, in any language.

## Considered Options

* Reject a directory of the formal base reached through a symbolic link
* Accept a symbolic link whose target stays below the root
* Follow symbolic links

## Decision Outcome

Chosen option: "Reject a directory of the formal base reached through a symbolic link", because it is the simplest option that keeps the directory inside the project on the real file system, and it treats symbolic links as Kukw already does for the files of the implementation and the tests.
The rule is stated by `PROJ_001`.

### Consequences

* Good, because neither a symbolic link outside the project nor one to its root can make Kukw read a formal base there, and the spec proves this on a model of the file system with symbolic links.
* Good, because the directory of the formal base that Kukw excludes from the files of the implementation and the tests is the directory that it reads.
* Bad, because a project cannot reach its formal base through a symbolic link, even one that stays inside the project; it sets `formalDir` to the directory instead.

## Pros and Cons of the Options

### Reject a directory of the formal base reached through a symbolic link

* Good, because it needs only to ask whether each directory on the way is a symbolic link, without resolving any.
* Good, because it treats symbolic links as Kukw does for the files of the implementation and the tests.
* Bad, because it rejects symbolic links that would keep the formal base inside the project.

### Accept a symbolic link whose target stays below the root

* Good, because it allows every symbolic link that keeps the formal base inside the project.
* Bad, because the directory that Kukw reads is then not the path that it excludes from the files of the implementation and the tests, so both would have to compare real paths.
* Bad, because the spec would have to model how real paths are found, and no use of such a link is known.

### Follow symbolic links

* Good, because it needs no check.
* Bad, because the formal base can be outside the project or its root, while the spec seems to prove that it cannot.
