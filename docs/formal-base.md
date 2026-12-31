# The formal base of a target project

The formal base of a target project is its requirements and its specs, which Kukw builds and checks as a Lean package of their own (see the [terminology](vision.md#terminology)).
This document describes its form for every target project, Kukw included, as far as the requirements of Kukw do not state it.
The requirements of Kukw are in [formal/Requirements/](../formal/Requirements/), and are named below by their IDs.

<a id="directory"></a>

## Directory

The formal base is in the directory `formal/` at the root of the project, or in the directory that the setting `formalDir` of `kukw.config.toml` sets, as `PROJ_001` states.
The names and the layout inside the directory are the same in every project, so that Kukw finds them without a configuration.

`.kukw/` is the directory at the root of the project where Kukw keeps its local working state and cache.
It is ignored by version control, and nothing tracked is stored in it.

<a id="layout"></a>

## Layout

| Path in the directory | Holds |
| --- | --- |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The configuration of the Lake package. It depends on Kukw, which also provides Veil. |
| `Requirements.lean`, `Requirements/` | The library `Requirements`: the requirements of the project, one module `Requirements/<Area>.lean` for each requirement area (see [Requirements](#requirements)), and the glossary, `Requirements/Glossary.lean` (see [Glossary](#glossary)). A project without terms has no glossary. |
| `Specs.lean`, `Specs/` | The library `Specs`: the specs of the project (see [Specs](#specs)). A project without specs has no `Specs.lean`. |

- `Requirements` and `Specs` are the default targets of the package, and each builds every module in its directory, also one that its root module does not import. So building the formal base runs every model check and every proof.
- The root modules `Requirements.lean` and `Specs.lean` import every module of their library. The `kukw` commands read only the root modules and the modules that they import, as `REQ_001`, `TRACE_003`, `CHECK_001` and `VIEW_001` state, as they were last built, as `PROJ_003` states.
- The module names `Requirements` and `Specs` must be unique among the packages of a build.

<a id="imports"></a>

## Imports

```mermaid
flowchart BT
    kukw["Kukw (with Veil)"]
    req["Requirements"]
    specs["Specs"]

    req --> kukw
    specs --> kukw
    specs --> req
```

An arrow points from a library to a library it may import.

- `Requirements` imports from Kukw only the commands that declare requirements, `Kukw.Requirement`, and does not import Veil, so that requirements are built without Veil.
- `Specs` imports Veil, the requirements its links need, and from Kukw only what Kukw provides for writing specs, such as `Kukw.TraceLink`.
- A spec does not import the implementation it models: the implementation follows the model, not the other way round.
- The implementation and the tests of the project do not depend on the formal base. They live where the language of the project puts them, and link to the formal base with trace links, as `TRACE_004` states, not by importing them.

<a id="lean-module-system"></a>

## Lean's module system

- Every Lean file of the formal base uses Lean's module system: it starts with `module`.
- The `requirement_area`, `requirement`, `withdrawn_id` and `glossary_term` commands make public declarations with their values exposed, so that specs can refer to them and read them. They also work in files that do not use the module system.
- A module of `Requirements` imports `Kukw.Requirement` with `public import`, and a module of `Specs` that holds a Veil model imports Veil with `public import Veil`.

<a id="requirements"></a>

## Requirements

What is not declared, such as a [draft requirement](vision.md#terminology), is not part of the formal base, and Kukw does not see it.
A requirement is a Lean declaration made with the `requirement` command of `Kukw.Requirement`, in the module of its area:

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  acceptance
    /-- `kukw --version` prints the version of Kukw. -/
    criterion prints_version tested
      when "`kukw --version` is run"
      shall "print `kukw` followed by its version on standard output"
    /-- The version follows Semantic Versioning. -/
    criterion semantic_version proved
      shall "show its version in the form of Semantic Versioning"
```

- The doc comment is the statement of the requirement. The commands reject a requirement without a statement.
- `title` is a short title.
- `acceptance` declares one or more acceptance criteria, with their names, verification levels and patterns, as `REQ_003`, `REQ_005` and `REQ_006` state (see [Acceptance criteria](#acceptance-criteria)). The name of a criterion is one identifier of Lean without `«»`, because links use it, also in `kukw:` comments. Lean takes there Latin letters, also with the accents of many languages, most Greek letters, digits after the first character, `_` and `'`, but not, for example, spaces, hyphens, or Arabic, Chinese, Cyrillic, Japanese or Korean characters. Its statement and the slots of its pattern may be in any language.
- `title` and `acceptance` are written in this order.
- A requirement has no verification level of its own: each of its criteria has one (see [Verification levels](#verification-levels)).
- A requirement holds nothing else: no stage, no version, no origin and no links to its artifacts. Its status is tracked outside it, and its artifacts link to it.
- The statement and the criteria explain the requirement on their own, together with the definitions of the terms that they refer to (see [Glossary](#glossary)). What was learned during clarification is written into them; the questions themselves are not recorded. A requirement that becomes complex is split into simpler requirements.
- When a requirement is no longer wanted, its ID is withdrawn with `withdrawn_id`, which takes the place of the requirement, as `REQ_002` states. What is withdrawn is the ID, which stays recorded; the requirement is gone. A withdrawal is never removed, and a requirement leaves the module of its area only when its ID is withdrawn; Kukw cannot detect a violation of either rule.

<a id="acceptance-criteria"></a>

### Acceptance criteria

Each acceptance criterion gives, right after its name, the verification level decided for it during clarification, as `REQ_006` states, and then a pattern of [EARS](https://alistairmavin.com/ears/) (Easy Approach to Requirements Syntax), as `REQ_005` states.
After its name and its level, a criterion gives the keywords of its pattern, each followed by a string, the text of its slot:

| Keyword | Slot | Pattern |
| --- | --- | --- |
| `where` | A feature that the response depends on. | Optional feature |
| `while` | A state in which the response applies. | State-driven |
| `when` | An event that triggers the response. | Event-driven |
| `if` | An unwanted behavior, such as an error of the user, that triggers the response. | Unwanted behavior |
| `shall` | What the system does. | Ubiquitous, when it is the only keyword |

- The keywords come in the order of the table, and every keyword but `shall` may be left out. A criterion has at most one of `when` and `if`. There is no `then` after `if`.
- There is no slot for the system: the subject of every criterion is the system whose requirement it is, and the slot after `shall` holds what it does, such as `"report an error"`.
- The keywords are fixed, and the text of the slots may be in any language.
- The text of a slot refers to a term of the [glossary](#glossary) as `{name}`, and the character `{` is written `\{`, as `REQ_007` states.
- The doc comment summarizes the criterion in natural, readable text, in the language of the project, rather than repeating its slots. It can be read on its own. It may leave out details that the slots state, but it does not contradict them or claim more than they do.

The criteria are written as follows:

- A criterion states one claim, so that a property, a theorem or a test can be linked to it on its own: one condition, with one or more responses of the same verification level. Responses with different levels, such as a response that is proved and one that is tested, are split into two criteria with the same condition. Together, the criteria cover the statement, also in the cases outside normal use, except those that a criterion of another requirement states or that clarification leaves out on purpose ([docs/clarification.md](clarification.md#outcome-of-a-case)).
- A term is defined once, in the [glossary](#glossary), and the criteria refer to it, also when a single requirement uses it.

These are guidelines for writing criteria, not rules that every criterion has to meet:

- A criterion states behavior that a user of the system observes. Take care not to write how the system works inside, such as the function that reads an ID: that is left to the specs.
- A form that a user writes or reads, such as the syntax of a declaration or the form of an ID, is stated by a requirement, also when a term names the form. It is best stated as a pair of criteria in one requirement: a criterion that the system accepts the form, "accept as the … a …", which is Ubiquitous, or State-driven when the form applies only in a state, and an Unwanted criterion, with the same state, that anything else is an error. Other criteria can refer to the form through that behavior, such as "the ID that `requirement` accepts as the ID of a requirement".

<a id="verification-levels"></a>

### Verification levels

The verification level of a criterion is how strongly it is guaranteed. The levels are ordered from the weakest to the strongest:

| Level | Meaning | What links to the criterion |
| --- | --- | --- |
| `untested` | Clarified, and not tested. | Theorems and declarations of Veil models, as below, or nothing. |
| `tested` | Tests check it. | Tests, with `tests` comments ([docs/trace-links.md](trace-links.md)); a spec may link theorems and declarations of Veil models, as below. |
| `modelChecked` | Properties of a Veil model formalize it, and model checking checks them. | Only declarations of Veil models, each linked inside its model, at least one of them a property. |
| `proved` | A spec formalizes it, and its proofs are complete. | Theorems with their propositions, and temporal properties of Veil models linked inside their models with their formulas ([Propositions in Veil's temporal logic](#temporal-propositions)), whose proofs are complete. |

At `modelChecked` and `proved`, the implementation follows the predicates, the functions and the actions that the propositions write, with `follows` comments ([docs/trace-links.md](trace-links.md#what-a-comment-names)). At every level, a spec links to the criterion only theorems, with their propositions, and declarations of a Veil model inside that model, as `TRACE_001` states. The declaration that represents what a term of the [glossary](#glossary) names is linked to the term instead.

- The level of each criterion is decided during clarification, for each criterion on its own: the project chooses how strongly each criterion is to be guaranteed (see [docs/vision.md](vision.md#formalize-what-matters)). A criterion is decided at `modelChecked` or `proved` only when a spec can formalize it.
- `kukw check-links` reports a criterion at `proved` that no spec links to, a criterion at `modelChecked` to which no property of a Veil model is linked, and every link that the level of its criterion does not allow, as `TRACE_003` states, a criterion at `tested` that no test names, as `TRACE_005` states, and a formalized criterion at `modelChecked` or `proved` of whose predicates, functions and actions no implementation follows one, or whose propositions do not use the declaration of a term that it refers to ([below](#use-of-declarations)), as `TRACE_007` states.
- `kukw check-axioms` checks that the proofs of what is linked to a criterion at `proved` are complete, as `TRACE_002` and `CHECK_001` state. Below `proved`, a proof may depend on `sorryAx`.

<a id="ears-and-veil"></a>

### The patterns of EARS in a Veil model

A criterion at `modelChecked`, or at `proved` and formalized in a Veil model, maps onto the model by its slots. The response maps onto a property, and the condition onto the rest of the model:

| Slot | Maps onto |
| --- | --- |
| `shall` | A `safety` or `invariant` property, which `#model_check` checks in every reachable state. |
| `when` | An `action` or a `transition`. |
| `if` | The `require` of an action, and ghost state that records the violation, such as a flag that the action sets and that the property states is never set. |
| `while` | A state predicate in the property or in a guard, or which actions the model has. |
| `where` | A `param`, an `immutable` component, an `assumption`, an `instantiate`, or the instance of `#model_check`. |

- Besides the properties, a criterion at `modelChecked` may be linked to the other declarations of its model that `formalizes` can name, such as actions, transitions, ghost relations and assumptions. A property written with ghost flags has the condition of its criterion in the actions that set the flags; linking them lets a review check that the property has the condition that the criterion names. The machine checks the same thing as with the properties alone.
- For a criterion at `proved`, the property is a formula of Veil's temporal logic, which names the actions and needs no ghost flag ([below](#temporal-propositions)).
- Which slot a linked declaration formalizes is not checked by the machine. Review checks it.
- That a model check is not vacuous is not checked by the machine either. Review checks that:
  - the instance of `#model_check` enables every action of the model. Veil shows the actions that it never enables in the action coverage of the model check, in the editor;
  - each criterion is stated by a linked property, and does not hold only because of a guard of an action;
  - a ghost flag that a property states is never set would be set by a reachable step if the model broke the criterion, such as with a guard removed.

  A mutation tried by hand, such as removing a guard and seeing the model check fail, shows the last two. Kukw does not record or repeat mutations.
- A criterion that is formalized in Lean without Veil, with no transition system, is decided at `proved`.

<a id="temporal-propositions"></a>

### Propositions in Veil's temporal logic

A link from a criterion at `proved` to a property of a Veil model states the proposition that formalizes the criterion, as a formula of Veil's linear temporal logic, as `TRACE_001` states:

```lean
temporal (only := verify) [elected_once]
  □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝))
prove_temporal_by [elected_once]
  …

prove_progress_by
  …

formalizes CORE_001.elected_once
  as □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝))
  with elected_once
```

Write the formula from the criterion, not from the proof that exists. These forms cover most criteria:

| Criterion | Formula |
| --- | --- |
| Something never holds, or always holds, in the state of the system. | `□ ⌜ P ⌝` |
| An action is accepted only when `P` holds, or is an error when `P` fails. | `□ (∀ x, (⟨ a x ⟩ → ⌜ P x ⌝))` |
| What holds stays as it is. | `∀ x, □ (⌜ P x ⌝ → ◯ ⌜ P x ⌝)` |
| Something happens eventually. | `◇` and `↝`, under fairness, `𝒲ℱ a` or `𝒮ℱ a` |

- The formula means what Veil says it means. Kukw has Veil read it, and compares it with the property.
- `⟨ a ⟩` holds of every step with the same effect as the action `a`, also when another action took it.
- A formula speaks of infinite runs only, so in a model that gets stuck it can hold although a reachable state violates it. `prove_progress_by` therefore proves, once for the model, that every state has a next one: for each `th` and `st` with the assumptions `hass` and the invariants `hinv`, there is a state `st'` with `NextStep th st st'`. A model that ends normally needs an action that does nothing.
- Veil states the theorem of a property for runs in which the invariants of the model hold. `#gen_theorems` proves them, so it is run before the link. A model with a `trusted invariant`, which Veil assumes without a proof, has no link with a formula.
- A theorem about the runs of a model, such as the one of `prove_temporal_by`, is not linked itself, because the invariants that it assumes would not be checked. `kukw check-links` reports it, as `TRACE_003` states.
- The `invariant` and `safety` properties of the model support the proofs, and `#model_check` checks them.
- A variable of a model has a name of its own. Veil binds variables around what a model writes, such as one for each component of the state, so that one name can mean another thing than it seems to. A variable, such as a parameter of an action, a quantified variable or a `let`, is therefore an error, in every module that imports `Kukw.TraceLink`, when it has one of these names, also where nothing is hidden:
  - that of a component of the state, or of a parameter of the model;
  - that of a variable that Veil names after a component, such as `leader'` or `leader_conc` for a component `leader`;
  - that of another variable that Veil binds there: `st`, `st'`, `th`, `s₀`, `s₁`, `r₀`, a Greek letter such as `σ`, `ρ` or `χ`, or a name that starts with `__veil_`.

  Proofs and commands of Lean, such as a `def`, may use these names.
- Where a model uses a ghost relation, Veil adds the state, so `voted n` is about the state of the model. A command of Lean has no such state: in a `def` with a variable or a definition called like a component, `voted n` is about this instead. Kukw looks at the finished definitions, and reports each one that gives a ghost relation or a property another state than that of the model, or, in a command of Lean, a value for a `param` that is no type. Write a `ghost relation` instead of such a `def`, or give the theory and the state as variables, such as `voted n th st`.
- A component or a parameter of the model that has the name of a variable that Veil binds for another component, such as `leader'` in a model with a `transition`, is an error too, at `#gen_spec` and at a link with a formula.
- An action or a `transition` is declared directly in the model. Below `set_option … in` or `open … in`, or in a `section` or a `namespace` opened inside the model, Veil leaves it out of the model without an error, and proves the properties as if it were not there. Kukw reports it as an error at `#gen_spec` and at a link with a formula. Write `set_option` without `in` before the model instead. `#gen_spec` is written directly in the model too: after a `section` that has it, Veil takes further actions, about which nothing is proved, so a link with a formula in this `section` is an error. The proofs and the links can be in a `section` after `#gen_spec`.
- A model with a link with a formula is written without `program`, with which Veil describes a system by the program that its nodes run. Veil writes the declarations of the model for it, and these are not in the source: with a component `n` of the state, the ghost relation `halted (n : node)` that Veil adds speaks of the node of the state, whatever its argument is. Such a link is an error. To link such a model, put `#desugar_program` after the `program`, and replace it and its `network`, `message` and `var` by the plain commands that Veil prints. Kukw then looks at these like at any others.
- The machine finds what goes wrong by accident. What it does not check, review does. Review checks that:
  - an action that a formula names can happen, as for a model check;
  - the spec does not change the syntax that it is written in, such as with a macro that gives `formalizes` or `temporal` another meaning;
  - no declaration or variable of a model takes the place of a constant that Veil writes into the model as text, such as one called `And`, `Option` or `VeilM.assume`. The model would say something else than it seems to. A variable that is only passed on as an argument, such as a parameter `id` of an action, takes the place of nothing;
  - no `#guard_msgs` hides an error of a command of the model, whether it is in front of the command or quoted in it, as in `` `(command| #guard_msgs in …) ``. Veil can go on without what it rejects, or mix a model that is opened again with the first one, and proves the properties of what is left. The errors that Kukw reports for a command, such as one for the name of a variable, are hidden in the same way, and Lean runs no linter for a command that quotes `#guard_msgs`.

<a id="glossary"></a>

### Glossary

The glossary defines the terms of the requirements, each once, so that a term, and how the specs and the implementation treat what it names, is reviewed in one place.
A term that a single requirement uses is defined here too, so that the specs can link to it.
A term is declared with the `glossary_term` command of `Kukw.Requirement`, as `REQ_007` states:

```lean
glossary_term formal_base where
  display := "formal base"
  definition := "the requirements and the specs of a project"

glossary_term not_built where
  display := "not built"
  definition := "a {formal_base} that `lake build` has not built yet"
```

A criterion refers to it in a slot, such as `if "the {formal_base} is {not_built}"`.

- The terms are Lean declarations in the module `Requirements/Glossary.lean`. The modules of the areas import it, and it imports none of them. No area has a module of this name. A declaration of a term in another module is an error.
- A term has a reference name, a definition, and optionally a display name. References and links use the reference name, which is one identifier of Lean without `«»`; the display name and the definition may be in any language. `kukw show-requirements` shows a reference as the display name, or as the reference name when there is none, and with a color of its own when it shows colors. It also shows the terms that the criteria of a requirement refer to, with their definitions, as `VIEW_001` states.
- A definition may refer to other terms, as a slot does. A term is declared before the definitions that refer to it.
- The display name is put into the sentence as it is, so it is worded to fit there, and a criterion is worded so that it needs no inflection.
- The definition is worded as what a user of the system observes. It names no declaration of a spec and no function of the implementation: a spec links its declaration to the term, and the implementation follows the declaration.
- A term has no verification level. Behavior that is to be tested or proved is stated in a criterion, which may refer to the term.
- A criterion refers to a term in the text of its slots, and Lean resolves the reference when the formal base is built. Doc comments and the statement of a requirement hold no references: they name a term in plain words. A term written in plain words, without a reference, is not found by a machine: review checks it.
- For each term that a criterion at `modelChecked` or `proved` refers to in its own text, a proposition that formalizes the criterion uses the declaration that represents the term, so that nothing that the criterion speaks of is left out of the claim. `kukw check-links` reports a term whose declaration is not used ([The use of the declarations of terms](#use-of-declarations)).
- A spec links to a term the one declaration that represents what the term names ([What a link to a term shows](#links-to-terms)), with `formalizes <term> with <declaration>`, as `TRACE_006` states. It may be of any kind, such as a type, a predicate, a function, or an action or a component of the state of a Veil model, but not one that states a claim: a theorem or a property is linked to a criterion.
- A declaration represents one term only, because code that follows it names nothing else. When two words mean the same, they are one term, and when they do not, each needs a declaration of its own.
- A declaration is linked in the module that declares it. A type of Lean, of a library or of the implementation is not linked itself, but gets a name in the spec, such as `abbrev LastLogin := Nat`. So the spec says in one place what represents the term, and when an implementation detail changes, the change stays there. A declaration whose name needs `«»` is an error too, because no `kukw:` comment could follow it.
- A term has one declaration in all specs. A second link does not build where it sees the first one, and `kukw check-links` reports the others, as `TRACE_007` states. When several specs treat a term, the declaration is in a module that they import. When two Veil models use a word in different ways, it stands for two concepts, and each gets a term of its own.
- A term that a criterion at `modelChecked` or `proved` refers to in its own text needs a declaration, and `kukw check-links` reports it when it has none. Another term may have none. `kukw show-requirements` shows the declaration under the term, as the spec writes it, and says when one that is needed is missing or not used, as `VIEW_001` states.
- Code that represents or does what a term names follows the declaration of the specs ([docs/trace-links.md](trace-links.md#what-a-comment-names)). Kukw reports a declaration linked to a term that no implementation follows, and a term that no criterion refers to, directly or through the definitions of other terms, as `TRACE_007` states. Whether the treatment is adequate is judged by a person ([docs/vision.md](vision.md#validation)).

<a id="links-to-terms"></a>

#### What a link to a term shows

A proof speaks only of the declarations of the specs, and what it proves holds of the code as far as each of them has a counterpart there.
A link to a term shows how the system treats what the term names: a spec links the declaration that represents it, and the code that corresponds to it follows that declaration.
So a criterion, a proposition and the code speak of the same thing under one name.

What a term names decides which kind of declaration represents it:

| The term names | The declaration | Example, in the model of a warehouse |
| --- | --- | --- |
| a thing or a value | a type | "tracking number": `abbrev TrackingNumber := { s : String // isTracking s }` |
| what is said of something, and is recorded | a component of the state of a Veil model | "reserved": `relation reserved_for : item → order → Bool` |
| what is said of something, and follows from something else | a predicate, or a ghost relation of a Veil model | "available": `ghost relation available (i : item) := in_stock i ∧ ∀ o, ¬ reserved_for i o` |
| something that happens | an action of a Veil model | "ship": `action ship (i : item) (o : order) { … }` |
| what is found from something | a function | "delivery fee": `def deliveryFee (w : Weight) : Yen` |

```lean
formalizes tracking_number with TrackingNumber
formalizes reserved with reserved_for
formalizes ship with ship
```

- A component of the state or the theory of a Veil model is named by the model and its own name, such as `Warehouse.reserved_for`, also in a `kukw:` comment, or, in a link inside the model, by its own name alone, as `TRACE_005` states.
- A basic type of a Veil model, `type item` or `enum zone = { ambient, chilled }`, is no declaration of Lean. When a term names it, give it a name with `theory ghost function Cargo : Type := item`, and link that. A value of an `enum` gets a name too, such as with `theory ghost relation is_chilled (z : zone) := z = chilled`: a link of the value itself is an error, because the name that Veil makes for it stands in no spec.
- A predicate serves better than a type of the values that satisfy it when propositions apply it: `¬ used n` is shorter than `¬ ∃ i : UsedId, i.1 = n`. A type serves better where propositions quantify over the values or a function takes them.
- A value of a type often comes up as a condition, such as `o.status = .shipped`. Then define a predicate for it, `def isShipped (o : Order) : Prop := o.status = .shipped`, and link that instead of the constructor. A constructor serves where a proposition takes it as a value, such as `allows .shipped o`, or where it holds data, such as `Event.ship o`.

A link does not mean that the declaration can decide whether something is what the term names.
For example, a requirement says that a user who has not logged in for 365 days since the last login date and time is deleted, and "last login date and time" is a term.
A system that records this time as Unix time, and compares numbers, has a type for it, which follows the type that a spec links to the term:

```lean
-- kukw: follows Users.LastLogin
/-- When a user logged in last, as Unix time. -/
abbrev LastLoginDateTime := UInt64
```

- Whether the treatment is adequate is judged in review. A type for dates, or a string, might do as well, as long as the requirement is met.
- A spec that treats the term gives the type that represents it a name of its own, as the example does for the implementation, and links that. The two need not be the same type.
- What the system has to decide, such as whether it accepts a value, is stated in a requirement, by its criteria. The code that decides it follows the predicate or the function that says so, not the type.
- Several pieces of code may follow the one declaration of the specs. When they treat the term in different ways, review considers whether they should share code.
- When nothing in the code follows the declaration of a term, the requirements and the implementation may be drifting apart, or the term is too vague: ask what it consists of, and how it is used in practice. It may also name something that happens outside the system. The system knows of it only through what it learns, such as a report, an error or a time-out: ask in what form it learns of the event, and let the term of a criterion at `modelChecked` or `proved` name that.

When only some values of a type are meant, the spec defines a type of these values, with the constraint that they satisfy.
What the constraint is written with, such as a function, is not linked itself:

```lean
/-- A path without empty components. -/
abbrev PlainPath := { p : String // allowed p }
formalizes plain_path with PlainPath
```

- When a term covers several cases, the type covers them all, such as an inductive type with a constructor for each, or a constraint with `∨`.
- Kukw asks for no proof that a value satisfies the constraint. Whether one does, and whether the constraint is adequate, is judged in review.

In a Veil model, a `ghost function` gives a type that may speak of the state. Like the other declarations of a model, it is linked inside the model or after it.
It is declared before `#gen_spec`, and it is explained in a comment with `--`, because Veil accepts no doc comment there:

```lean
-- The areas that are declared.
ghost function Area : Type := { a : area // area_declared a }
```

Terms do not have to be complete from the start.
[docs/vision.md](vision.md#terms) describes how they come up in the cycle.

<a id="reviewing-terms"></a>

#### Questions for the review of terms

Whether a declaration and the code correspond is not always simple to tell, and only a person can judge it.
These questions help to find where they do not:

| What represents the term | What to ask |
| --- | --- |
| A type | What in the code stands for each value of the type? |
| A component of the state | How is the record of the code read, to tell whether the component holds? Are the states that the code cannot record excluded by a proof? |
| A constructor | Do the propositions take it as a value, or would a predicate say better what the term names? |
| A predicate, a function or an action | Does the code have the same conditions, and the same result or change? Can something come in between, where the action is one step? |
| A declaration that two specs use | Does what it names begin and end with the same events, is it under the same constraints, and does a change of one meaning always change the other? |

That a word seems obvious is no reason to leave it out of the glossary: people can mean different things by it without noticing, and a newcomer may not know it.
Whether everyone agrees on its meaning is answered with yes too easily, so ask for what shows a difference:

- What do people with different roles write, each on their own, when they define it?
- When does it begin and end, what does it include and leave out, and what counts as one of it?
- Can someone who does not know the word sort examples correctly from the text alone?

<a id="other-treatment"></a>

#### When a proposition treats a term in another way

A proposition may treat what a term names in another way than the declaration linked to the term does.
First ask whether the criterion speaks of something else, which needs a term of its own.
A term that stands for two things is easy to miss in the words of a requirement, and a spec shows it, because it has to say what it speaks of.

For example, the type linked to the term "archive" is a list of documents, and the proposition of a criterion on where an archive is read from speaks of a path.
The criterion is about the directory of the archive, not about the archive, so that directory becomes a term, and the criterion says which of the two it means.

When it is the same thing, the proposition uses the declaration.
When two specs need different views of the same thing, the declaration holds what both need, and each spec uses its part.

<a id="use-of-declarations"></a>

#### The use of the declarations of terms

`TRACE_007` states when a proposition uses a declaration: it names it, it writes it as a field or a constructor of a type that it names, or it names a declaration in whose own type it occurs, such as a field of a structure, a constructor or a function.
For example, the predicate linked to the term "in use" is `used`, and the type linked to the term "tracking number" is `TrackingNumber`:

| Proposition | Uses the declaration |
| --- | --- |
| `¬ used next` | `used`: yes, it names it. |
| `(find s).isSome`, with `find : String → Option TrackingNumber` | `TrackingNumber`: yes, the type of `find` names it. |
| `receive r = { item := r.item, day := r.day + 3 }`, with the field `Order.day` linked to a term | `Order.day`: yes, it writes the field in braces. |
| `¬ (declared next ∨ withdrawn next)` | `used`: no, it uses what `used` is defined with. |
| `isFree next`, with `def isFree (n : Id) : Prop := ¬ used n` | `used`: no, only the definition of `isFree` names it. |

`kukw check-links` says in its report of a term that is not used that the criterion may speak of another concept (see [above](#other-treatment)).

- The definitions of what a proposition names are not looked into, so that the terms of a criterion are seen in the proposition itself, and so that a proposition about a large function does not count as using every type in it. For the same reason, a structure that has a field of the type is no use of it, unless the proposition names the field.
- One of the propositions of a criterion has to use the declaration of a term, not each of them. The others may state only a part of the criterion, such as how a number is written.
- A term in a condition of the criterion counts as one in its response. The condition enters the proposition. When it cannot, such as for an assumption of a Veil model that no formula can name, the criterion is worded without the term.
- Of a formula or a property of a Veil model, what it writes itself counts, such as an action in `⟨ ship i o ⟩` or a component of the state, and not what an action that it names requires or does. The type of a component of the state or the theory counts when the formula or the property names the component, as that of a field does. A formula with a type that a `ghost function` gives is proved by unfolding the type before `unveil_temporal`, such as with `simp only [Area, Subtype.exists]`. Veil cannot generate a proof of a verification condition for every action or property that uses such a type itself.
- When a proposition is written over a type with a constraint, such as `∀ p : PlainPath, …`, the constraint need not be repeated as a hypothesis, and that a value has the constraint is stated as `∃ p : PlainPath, p.1 = s`.
- Whether the proposition says the right thing of the declaration is judged in review, such as whether a type stands only in a hypothesis that nothing needs.

<a id="words"></a>

#### The words of the propositions

What a proof shows of the code depends on every declaration that the proposition speaks of, also on one that represents no term.
`kukw show-requirements` shows below each criterion at `modelChecked` or `proved` the words of its propositions, as `VIEW_001` states: the declarations that their text writes, each with the term that it represents and the code that follows it.

```text
Words of the propositions:
  Warehouse.ship: represents ship
    followed at src/shipping.py:12-40
  Warehouse.available: represents no term
    followed at src/stock.py:8-15
  Warehouse.Route: represents no term, and no code follows it
```

- `TRACE_007` states what the words are. What only Lean or Veil adds to a proposition is none, such as the constraint of a type, and a field or a constructor counts as its type, unless it represents a term itself. A type that only annotates, such as `Count` in `(size o : Count)`, is none when Lean leaves it out of the proposition. A theorem that the proposition applies is none, and neither is a value of an `enum` of a Veil model.
- A word without a term or without code is no error. Many declarations only help to state a proposition, and words become terms step by step ([docs/vision.md](vision.md#terms)).
- In review, ask of a word without a term whether the requirement leaves something unexplained that its reader needs to know. Ask of a word without code what in the code stands for it, and whether the proof still says something of the code when nothing does. Ask also whether it is what the system does: one predicate, function or action with code is enough for `kukw check-links`, so in `∀ o, isShipped o → isShipped (update o)`, code for `isShipped` alone hides that `update` has none.

<a id="ids-and-areas"></a>

### IDs and areas

- A requirement gets its ID when it is clarified, that is, when it is declared. An ID is never changed or reused.
- An ID is a Lean identifier: the prefix of a declared area, an underscore, and a number padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`. Each number has only this one form, so that `CORE_001` and `CORE_0001` cannot both be declared, as `REQ_004` states. The ID is the name of the declaration, and it is written in the same form everywhere, in Lean and in other languages.
- Numbers are given in sequence within an area, as `REQ_001` states: `kukw next-id <AREA>` shows the next ID.
- A project declares each of its areas once, with `requirement_area <PREFIX>` in the module of the area, whose doc comment describes the area and is not empty. The prefix is an upper-case letter from `A` to `Z` followed by such letters and digits, as `REQ_004` states.
- The commands reject an ID of another form, an ID whose area is not declared, and an ID or an area that is already declared, also in another module.

<a id="specs"></a>

## Specs

A spec formalizes acceptance criteria of requirements.
Each module of `Specs` holds one of these, and is named after what it models, such as `Specs/RequirementRegistry.lean`, not after a requirement area, because one spec may serve requirements of several areas:

- **A Veil model** of a part of the system, such as a component or a protocol, together with its properties, its model checks and the proofs of its properties, in one `veil module … end` block. Veil is used for transition systems, and where model checking is wanted.
- **The Lean definitions** of one part of the system, such as functions on data and formats, and the theorems about them, proved by hand. Such a module does not need to import Veil.

The criteria of a requirement may be formalized by a Veil model and Lean definitions together.
A Lean spec has no model check, so a criterion formalized only in Lean is decided at `proved`.

- The library `Specs` sets the option `veil.smt.trust` to `false`, so that Veil reconstructs a Lean proof from every result of the SMT solver instead of trusting it, and `veil.violationIsError` to `true`, so that a failed model check or proof is an error and fails the build. A spec does not change either option.
- A goal that Veil cannot reconstruct is proved by hand, or, in the proofs of a criterion whose decided verification level is below `proved`, left as `sorry`.
- A spec links to a term of the [glossary](#glossary) the declaration that represents what the term names, and to a criterion the theorems and the declarations of a Veil model that formalize it. Both are written with `formalizes`, as `TRACE_006` and `TRACE_001` state. One identifier after `formalizes` is a term, and a criterion is written `<ID>.<name>`. The proofs of a criterion to be proved are found from these links, as `TRACE_002` states, and checked by `kukw check-axioms`, as `CHECK_001` states.
