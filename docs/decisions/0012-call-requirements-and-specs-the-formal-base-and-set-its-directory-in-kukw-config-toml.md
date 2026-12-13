---
status: accepted
date: 2026-12-11
---

# Call the requirements and specs of a project its formal base, and set their directory in `kukw.config.toml`

## Context and Problem Statement

[Decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md) keeps the requirements and specs of every target project in a Lake package of its own, the formal package, in the directory `formal/` at the root of the project, with the names and the layout inside it fixed.
Its section [Location](0003-keep-requirements-and-specs-in-a-formal-package.md#location) plans a setting in a file `kukw.config.toml` at the root of the project, with `formal/` as the default, for a project that already uses `formal/` for something else or wants its requirements and specs elsewhere ([#28](https://github.com/Double-oxygeN/kukw/issues/28)).
The form of the file, the name of the setting, the paths it allows, and what Kukw does with a file it cannot use were left open.

The term "formal package" names a Lake package, which is how the requirements and specs are built, not what they are.
"Spec" already means only the formal specifications, such as a Veil model and its properties ([terminology](../vision.md#terminology)), so it cannot name the requirements and the specs together.
Once the directory can be set, the requirements, the messages of Kukw and the documents need one term for the requirements and specs of a project and one for where they live.

What are the requirements and specs of a project called, and how does a project set their directory?

## Decision Drivers

* Kukw finds the requirements and specs of every project the same way, without a configuration when the default is used (decision 0003).
* The term says what the requirements and specs are to the people who write them, and reads well in the acceptance criteria and the messages of Kukw.
* The directory of the requirements and specs stays inside the project, so that the project carries all of them with it, and stays apart from the implementation, so that the implementation does not depend on them (decision 0003).
* A file written for a later version of Kukw, with settings that are added later, can still be read.
* A mistake in the file is found, not silently replaced by the default.
* The rules hold for every target project, in any language ([decision 0008](0008-word-the-v1-goal-for-every-target-project.md)).

## Considered Options

The term:

* "Formal base"
* "Formal package", as before
* "Formal directory"
* "Formal sources"
* "Formal model"

The form of the setting:

* A top-level key `formalDir`, whose value is a string
* A table `[formal]` with a key `dir`

## Decision Outcome

Chosen options: "Formal base", because it names the requirements and specs of a project together as one body, like a code base, and reads well in the criteria and the messages; and "A top-level key `formalDir`, whose value is a string", because it is the shortest form, written in camelCase like the keys of `lakefile.toml`, and later settings can be added as other keys beside it.

### The formal base

* The **formal base** of a project is its requirements and specs, in the Lake package that decision 0003 describes. It replaces the term "formal package" in Kukw's requirements, messages, documents and code. The records before this one keep the term "formal package" for the same thing.
* The **directory of the formal base** is where it lives: `formal/` by default. The names and the layout inside the directory stay fixed, as decision 0003 describes.

### `kukw.config.toml`

* The settings of a project are in the file `kukw.config.toml` at its root, written in TOML. A project without the file uses the defaults. Settings added later are keys of the same file, beside `formalDir`.
* Every `kukw` command that reads the formal base reads the file in the working directory, where it is run, at the root of the project. It does not look for the file in the directories above, and it has no command or option to name another file.
* The setting `formalDir` is a string: the path of the directory of the formal base, relative to the root of the project, of one or more components separated by `/`, such as `spec/formal`. No component is empty, `.` or `..`, so the path is not absolute, and the directory is strictly below the root of the project, resolved without following symbolic links. The root itself is not allowed: for a project written in Lean, the formal base would then be the package of its implementation, which decision 0003 keeps apart.
* Without the setting, the directory of the formal base is `formal/`.
* A key that Kukw does not know is accepted and does not change any setting; the command prints a warning that names the key on standard error, and its exit status does not change.
* A file that is not valid TOML, a `formalDir` that is not a string or not an allowed path, and a directory set by `formalDir` that has no formal base are errors: the command says what is wrong, naming the file, and exits with status 1.

### Consequences

* Good, because a project can keep its formal base anywhere inside it, and a project that uses the default needs no file.
* Good, because the term names what the requirements and specs are, not how they are built, and "spec" keeps its narrow meaning.
* Good, because a file with settings of a later version of Kukw still works, and a misspelled key is still reported, as a warning.
* Good, because the directory of the formal base cannot leave the project or be its root, which the spec of the setting proves on a model of paths.
* Bad, because a misspelled `formalDir` falls back to `formal/` with only a warning; the command then usually fails, because the project has no formal base there.
* Bad, because the earlier records, such as 0003, 0004, 0009, 0010 and 0011, say "formal package", so a reader of them has to know that it is the formal base.
* Bad, because a project cannot keep its formal base outside its root, such as one formal base shared by several repositories.
* Neutral, because a symbolic link inside the project can still point outside it; Kukw follows it, as the file system does.

### Confirmation

The spec `FormalBaseDir` in Kukw's formal base proves, without an SMT solver, that the directory is `formal/` without the setting, that an allowed path names a directory strictly below the root, and that keys other than `formalDir` do not change the directory.
The tests of Kukw run its commands in fictional projects with a `kukw.config.toml`, and check its errors and warnings.

## Pros and Cons of the Options

### The term

#### "Formal base"

* Good, because it names the requirements and the specs together, as one body that a project builds up, like a code base or a knowledge base.
* Good, because it reads well where it is built or read: "the formal base is not built", "reads the formal base as it was last built".
* Neutral, because it is a new term, defined in the [terminology](../vision.md#terminology).

#### "Formal package", as before

* Good, because it needs no change.
* Bad, because it names how the requirements and specs are built, a Lake package, which is hard to read for a project that is not written in Lean.

#### "Formal directory"

* Good, because it matches `formalDir` and `formal/`.
* Bad, because it names a place, so sentences about the content read badly, such as "the formal directory is not built".

#### "Formal sources"

* Good, because it says that the requirements and specs are sources that are built.
* Bad, because it is plural, and it suggests source files rather than one body.

#### "Formal model"

* Bad, because it is easily confused with a Veil model, which is one spec.

### The form of the setting

#### A top-level key `formalDir`, whose value is a string

```toml
formalDir = "spec/formal"
```

* Good, because it is one line.
* Good, because later settings can be added beside it as other keys.

#### A table `[formal]` with a key `dir`

```toml
[formal]
dir = "spec/formal"
```

* Good, because settings about the formal base could be grouped in the table.
* Bad, because the names and the layout inside the directory are fixed, so no other setting about the formal base is planned for the table.

### Further choices

* **Paths outside the root, or the root itself.** Allowing any path was considered, so that several repositories could share one formal base. It was not chosen, because the formal base would then not be carried with the project, and the root itself would merge the formal base with the implementation of a project written in Lean.
* **Keys that Kukw does not know.** Rejecting them as errors was considered, so that a misspelled key is never missed. It was not chosen, because a file written for a later version of Kukw would then fail. Ignoring them silently was also considered; it was not chosen, because a misspelled key would go unnoticed.
* **Where the file is looked for.** Looking for it in the directories above the working directory was considered, so that the commands could be run anywhere in a project. It was not chosen, because the commands are run at the root of the project, as `kukw next-id` is, and a file in a directory above could belong to another project.

## More Information

The setting and the rules above are the acceptance criteria of `PROJ_001`, clarified in [#28](https://github.com/Double-oxygeN/kukw/issues/28).

What this record says about symbolic links, that the directory is strictly below the root "resolved without following symbolic links" and that Kukw follows a symbolic link inside the project that points outside it, is replaced by [decision 0015](0015-reject-a-directory-of-the-formal-base-reached-through-a-symbolic-link.md).
