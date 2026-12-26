module

public import Veil
public import Kukw.TraceLink
public import Kukw.VeilDeclarations
public import Kukw.VeilNames
public import KukwTest.Requirement
public import KukwTest.VeilNames.Record
meta import Kukw.VeilNames
meta import KukwTest.VeilNames.Record

/-!
Tests for `Kukw.VeilNames`, `Kukw.VeilState` and `Kukw.VeilDeclarations`, and the model
from which the data of the first is recorded.

The model uses each kind of declaration and statement of Veil around which Veil binds
variables. Every name of its own starts with `zz`, so that none is one that Veil binds.
-/

set_option veil.smt.trust false
set_option linter.unusedVariables false

open Lean Elab Command Kukw.VeilNames

/-- A class for the parameters of the model. -/
public class ZzClass (α : Type) where
  zz_top : α

record_veil_names veil module ZzModel

record_veil_names type zz_node
record_veil_names enum zz_kind = { zz_a, zz_b }
record_veil_names instantiate zz_class : ZzClass zz_node
record_veil_names immutable relation zz_edge : zz_node → zz_node → Bool
record_veil_names immutable individual zz_root : zz_node
record_veil_names relation zz_used : zz_node → Bool
record_veil_names individual zz_flag : Bool
record_veil_names individual zz_current : zz_kind
record_veil_names function zz_count : zz_node → Nat

record_veil_names #gen_state

record_veil_names assumption [zz_refl] ∀ zz_x, zz_edge zz_x zz_x
record_veil_names theory ghost relation zz_loop (zz_x : zz_node) := zz_edge zz_x zz_x
record_veil_names ghost relation zz_seen (zz_x : zz_node) := veil_let zz_y := zz_used zz_x; zz_y = true
record_veil_names ghost function zz_same : Bool := zz_flag

record_veil_names after_init {
  zz_used N := false
  zz_flag := false
  zz_current := zz_a
  zz_count N := 0
}

record_veil_names procedure zz_mark (zz_x : zz_node) {
  zz_used zz_x := true
  return zz_x
}

record_veil_names action zz_rest {
  zz_flag := zz_flag
}

record_veil_names action zz_step (zz_x : zz_node) {
  require zz_used zz_x
  assume zz_flag = false
  let zz_y ← pick zz_node
  let zz_z :| zz_used zz_z
  if zz_flag then
    zz_used zz_y := true
  else
    zz_count zz_x := zz_count zz_x + 1
  if zz_v :| zz_used zz_v then
    zz_used zz_v := false
  let zz_w ← zz_mark zz_x
  zz_used N := zz_used N
  zz_used zz_x := *
  zz_current := zz_b
  assert zz_flag = zz_flag
}

record_veil_names transition zz_move (zz_x : zz_node) {
  zz_used' = zz_used ∧ zz_flag' = zz_flag ∧ zz_current' = zz_current ∧ zz_count' = zz_count
}

record_veil_names invariant [zz_ok] zz_flag = zz_flag
record_veil_names safety [zz_safe] zz_used N → zz_used N

record_veil_names #gen_spec

record_veil_names temporal (only := verify) [zz_always] □ (∀ zz_x, (⟨ zz_step zz_x ⟩ → ⌜ zz_seen zz_x ∨ ¬ zz_seen zz_x ⌝))
record_veil_names temporal (only := verify) [zz_fair] (∀ zz_x, 𝒲ℱ (zz_step zz_x)) → □ ◇ ⌜ zz_flag = zz_flag ⌝

record_veil_names #gen_theorems

record_veil_names prove_temporal_by [zz_always]
  tclear hInit hNext hInv
  tmonotone
  unveil_temporal
  grind

record_veil_names prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.zz_rest, ?_⟩
  simp only [NextTr, zz_rest.ext.tr]
  exact ⟨_, rfl⟩

record_veil_names formalizes TEST_001.it_is_done
  as □ (∀ zz_x, (⟨ zz_step zz_x ⟩ → ⌜ zz_seen zz_x ∨ ¬ zz_seen zz_x ⌝)) with zz_always

-- The data of `Kukw.VeilNames.Data` is what this model gives. When it is not, the
-- error has the list to write there.
-- kukw: tests TRACE_001.variable_names
run_cmd do
  let recorded ← recordedVariables
  unless recorded == veilVariables do
    throwError "Kukw/VeilNames/Data.lean is out of date. The list is:\n{listText recorded}"

record_veil_names end ZzModel

/-! ## Names and states that mean something else than they seem to -/

/-- The errors of `source`, also those of the parser, each with its line. What the commands change is undone. -/
meta def errorsWithLines (source : String) : CommandElabM (List (String × Nat)) := do
  let saved ← get
  let context := Parser.mkInputContext source "<test>"
  let errorsOf (messages : MessageLog) : CommandElabM (List (String × Nat)) :=
    (messages.toList.filter (·.severity matches .error)).mapM fun message => return (← message.data.toString, message.pos.line)
  let found ← withReader ({ · with fileMap := context.fileMap }) do
    let mut parser : Parser.ModuleParserState := {}
    let mut found := []
    repeat
      let scope := (← get).scopes.head!
      let (command, next, messages) := Parser.parseCommand context
        { env := (← getEnv), options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
        parser {}
      parser := next
      found := found ++ (← errorsOf messages) ++ (← errorsOf (← Tactic.GuardMsgs.runAndCollectMessages command))
      if Parser.isTerminalCommand command then break
    return found
  set saved
  return found

/-- What the errors of `source` are about, each once: the variables and the components that may mean something else, and the declarations that use another state than that of the model. -/
meta def problemsIn (source : String) : CommandElabM (List String) := do
  let mut found := []
  for (text, _) in ← errorsWithLines source do
    for (start, stop) in [("'ZzTaken.", "' does not give"), ("in the model ZzTaken, '", "' is the name of"), ("in the model ZzTaken, Veil binds '", "' for")] do
      let _ :: rest@(first :: _) := text.splitOn start | continue
      if (first.splitOn stop).length == 1 && start == "'ZzTaken." then continue
      let rest := start.intercalate rest
      found := ((rest.splitOn stop).head!.splitOn ".").head! :: found
  return found.eraseDups

/-- A model with the declarations `state` of its state, the commands `commands` after `#gen_state`, an action with the body `body`, the commands `after`, and the commands `last` after `#gen_spec`. -/
meta def zzModel (state commands body : String) (parameters after last := "") : String :=
  s!"veil module ZzTaken\nrelation flag (b : Bool)\n{state}\n#gen_state\n{commands}\nafter_init \{\n  flag B := false\n}\naction set_flag (b : Bool) {parameters} \{\n  {body}\n}\n{after}\ninvariant [ok] flag true ∨ ¬ flag true\n#gen_spec\n{last}\nend ZzTaken\n"

-- Whatever brings the other variable or value there, the name or the declaration is
-- reported. Where a variable changes the state of a ghost relation, both are.
-- kukw: tests TRACE_001.ghost_state, TRACE_001.variable_names, TRACE_001.component_names
run_cmd do
  let set := "flag b := true"
  let mut wrong : List String := []
  for (what, expected, source) in [
      ("nothing", ([] : List String), zzModel "" "" set),
      ("a parameter of a ghost relation called like the state", ["chosen"], zzModel "individual chosen : Bool"
        "ghost relation seen (chosen : Bool) := flag chosen" set),
      ("a parameter of a ghost function called like the state", ["chosen"], zzModel "individual chosen : Bool"
        "ghost function seen (chosen : Bool) : Bool := chosen" set),
      ("a parameter of a transition called like the state", ["chosen"], zzModel "individual chosen : Bool" "" set
        (after := "transition choose (chosen : Bool) {\n  flag' = flag ∧ chosen' = chosen\n}")),
      ("a parameter of a transition called like the next state", ["chosen'"], zzModel "individual chosen : Bool" "" set
        (after := "transition choose (chosen' : Bool) {\n  flag' = flag ∧ chosen = chosen'\n}")),
      ("a variable called like a field of the next state", ["flagconc"], zzModel "" "ghost relation seen := flag true" set
        (after := "transition choose {\n  (let flagconc := flagconc'; seen) ∧ flag' = flag\n}")),
      ("a quantifier of a formula called like the state", ["chosen"], zzModel "individual chosen : Bool" "" set
        (last := "temporal (only := verify) [always] □ (∀ chosen : Bool, ⌜ flag chosen ⌝)")),
      ("a quantifier called like the state", ["all", "chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ chosen : Bool, isChosen chosen" set),
      ("a local called like the state that Lean binds again", ["seen", "chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation seen := Id.run (do\n  let mut chosen := chosen\n  if flag true then chosen := true\n  return isChosen chosen)" set),
      ("a variable called like the state that a `match` binds again", ["fits", "size"], zzModel "immutable individual size : Nat"
        "ghost relation small (n : Nat) := n < size\nghost relation fits (n : Nat) := ∀ size : Fin n, (match n with | 0 => True | m + 1 => small size.val)" set),
      ("a variable called like the state that a tactic binds again", ["always", "chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen" set
        (last := "temporal (only := verify) [always] □ (∀ chosen : Bool, ⌜ by { induction (0 : Nat) generalizing chosen with | zero => exact isChosen chosen | succ k ih => exact isChosen chosen } ⌝)")),
      ("a quantifier called like a parameter of the model", ["size"], zzModel "param size : Nat"
        "ghost relation small (n : Nat) := n < size\nghost relation all := ∀ size : Nat, small size" set),
      ("a variable called like a parameter of the model that a `match` binds again", ["size"], zzModel "param size : Nat"
        "ghost relation small (n : Nat) := n < size\nghost relation fits (n : Nat) := ∀ size : Fin n, (match n with | 0 => True | m + 1 => small size.val)" set),
      ("a `let` from which Veil takes the field of the state", ["all", "chosen"], zzModel "individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ field : χ State.Label.chosen, (let chosen := (χ_rep State.Label.chosen).get field; isChosen chosen)" set),
      ("a `let` from which Veil takes a term as the field of the state", ["all", "chosen"], zzModel "individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ field : Unit → χ State.Label.chosen, (let chosen := (χ_rep State.Label.chosen).get (field ()); isChosen chosen)" set),
      ("a variable called like the state of an action", ["__veil_state"], zzModel "individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ field : χ State.Label.chosen, (let __veil_state : State χ := ⟨flag_conc, field⟩; isChosen true)" set),
      ("a component called like the next state", ["chosen'"], zzModel "individual chosen : Bool\nimmutable individual chosen' : Bool" "" set
        (after := "transition choose {\n  flag' = flag ∧ chosen' = true\n}")),
      ("a parameter of the model called like the next state", ["chosen'"], zzModel "param chosen' : Bool\nindividual chosen : Bool" "" set
        (after := "transition choose {\n  flag' = flag ∧ chosen' = true\n}")),
      ("a component called like a variable for another", ["__veil_chosen"], zzModel "immutable individual chosen : Bool\nindividual __veil_chosen : Bool" "" set),
      ("a component called like a variable for another, without `#gen_state`", ["__veil_chosen"],
        (zzModel "immutable individual chosen : Bool\nindividual __veil_chosen : Bool" "" set).replace "#gen_state\n" ""),
      ("a parameter of an action called like the state", ["chosen"], zzModel "individual chosen : Bool" "" set (parameters := "(chosen : Bool)")),
      ("a parameter of a theory ghost called like the state", ["chosen"], zzModel "individual chosen : Bool"
        "theory ghost relation same (chosen : Bool) := chosen = true" set),
      ("a quantifier called like the state that a formula has in one state", ["chosen"], zzModel "individual chosen : Bool" "" set
        (last := "temporal (only := verify) [always] □ ⌜ ∀ chosen : Bool, flag chosen → flag chosen ⌝")),
      ("a local called like the state", ["chosen"], zzModel "individual chosen : Bool" "" "let mut chosen := b\n  if flag b then\n    chosen := true\n  flag chosen := true"),
      ("a `let` called like the state", ["chosen"], zzModel "individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := (let chosen := !chosen; isChosen chosen)" set),
      ("a local called like a variable that Veil binds", ["st"], zzModel "" "" "let mut st := b\n  if flag b then\n    st := true\n  flag st := true"),
      ("a local called like one of Veil's own names", ["__veil_index_0"], zzModel "" "" "let __veil_index_0 := b\n  flag __veil_index_0 := true"),
      ("a parameter of an action called like one of the model", ["size"], zzModel "param size : Nat" "" set (parameters := "(size : Nat)")),
      ("a name of the state in a model without `#gen_state`", ["chosen"],
        (zzModel "individual chosen : Bool" "ghost relation seen (chosen : Bool) := flag chosen" set).replace "#gen_state\n" ""),
      ("a variable called like the state that `rename` names", ["all", "chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ b : Bool, (by rename Bool => chosen; exact isChosen chosen)" set),
      ("a variable of a ghost relation that a macro writes", ["chosen"], zzModel "individual chosen : Bool"
        "macro \"zz_ghost \" x:ident : command => `(ghost relation $(Lean.mkIdent `seen):ident := ∀ $x:ident : Bool, $(Lean.mkIdent `flag) $x)\nzz_ghost chosen" set),
      ("a variable of a `def` that Veil takes for the state", ["all"], zzModel "immutable individual chosen : Bool"
        "theory ghost relation isChosen (b : Bool) := b = chosen\ndef all : Prop := ∀ chosen : Bool, isChosen chosen" set),
      ("a variable of a `def` that a `match` binds again", ["fits"], zzModel "immutable individual size : Nat"
        "theory ghost relation small (n : Nat) := n < size\ndef fits (n : Nat) : Prop := ∀ size : Fin n, (match n with | 0 => True | m + 1 => small size.val)" set),
      ("a variable of a `def` that Veil takes for a parameter of the model", ["all"], zzModel "param size : Nat"
        "theory ghost relation small (n : Nat) := n < size\ndef all : Prop := ∀ size : Nat, small size" set),
      ("a variable of a `def` that Lean binds by itself", ["fits"], zzModel "immutable individual size : Nat"
        "theory ghost relation small (n : Nat) := n < size\ndef fits (x : Fin size) : Prop := small x.val" set),
      ("a parameter of the model that Lean binds in a `def` by itself", ["fits"], zzModel "param size : Nat"
        "theory ghost relation small (n : Nat) := n < size\ndef fits (x : Fin size) : Prop := small x.val" set),
      ("a definition that Veil takes for the state in a `def`", ["all"], zzModel "immutable individual chosen : Bool"
        "theory ghost relation isChosen (b : Bool) := b = chosen\ndef chosen : Bool := true\ndef all : Prop := isChosen true" set),
      ("a constant of Lean that Veil takes for the state in a `def`", ["all"], zzModel "immutable individual zero : Nat"
        "theory ghost relation isZero (n : Nat) := n = zero\nopen Nat in\ndef all : Prop := isZero 0" set),
      ("a field that a structure inherits", ["ZzChoice"], zzModel "immutable individual chosen : Bool"
        "theory ghost relation isChosen (b : Bool) := b = chosen\nstructure ZzBase where\n  chosen : Bool\nstructure ZzChoice extends ZzBase where\n  ok : isChosen true" set),
      ("a `have` without a name", ["all", "this"], zzModel "immutable individual this : Bool"
        "theory ghost relation isThis (b : Bool) := b = this\nghost relation all := ∀ b : Bool, (have := b; isThis this)" set),
      ("a `have` without a name in a `def`", ["all"], zzModel "immutable individual this : Bool"
        "theory ghost relation isThis (b : Bool) := b = this\ndef all : Prop := ∀ b : Bool, (have := b; isThis this)" set),
      ("a constant that a ghost relation takes for the state in the type of a parameter", ["low"], zzModel "immutable individual zero : Nat"
        "theory ghost relation isZero (n : Nat) := n = zero\nopen Nat in\nghost relation low (x : {n : Nat // isZero n}) := x.val = 0" set),
      ("a binder that a macro writes for the state", ["low"], zzModel "immutable individual chosen : Bool"
        "theory ghost relation isChosen (b : Bool) := b = chosen\nmacro \"zz_all \" : term => `(∀ $(Lean.mkIdent `chosen):ident : Bool, $(Lean.mkIdent `isChosen) true)\nghost relation low := zz_all" set),
      ("a variable that Veil binds", ["χ_rep"], zzModel "" "" s!"let χ_rep := fun f => χ_rep f\n  {set}")] do
    let found ← problemsIn source
    unless found == expected do
      wrong := s!"with {what}, {found} is reported, not {expected}" :: wrong
  unless wrong.isEmpty do throwError (String.intercalate "\n" wrong.reverse)

/-- Every form of a declaration of Lean, also with a private part, with `NAME` for its name and `PROP` for a proposition that it contains. -/
meta def declarationForms : List (String × String) := [
  ("def", "def NAME : Prop := PROP"),
  ("abbrev", "abbrev NAME : Prop := PROP"),
  ("opaque", "opaque NAME : Prop := PROP"),
  ("theorem", "theorem NAME (h : PROP) : PROP := h"),
  ("recursiveTheorem", "theorem NAME (h : PROP) : Nat → PROP\n  | 0 => h\n  | n + 1 => NAME h n"),
  ("instance", "instance NAME : Inhabited Prop := ⟨PROP⟩"),
  ("recursive", "def NAME : Nat → Prop\n  | 0 => True\n  | n + 1 => PROP ∧ NAME n"),
  ("wellFounded", "def NAME (n : Nat) : Prop := if h : n = 0 then True else PROP ∧ NAME (n - 1)\ntermination_by n"),
  ("partial", "partial def NAME (n : Nat) : Prop := PROP ∧ NAME (n + 1)"),
  ("unsafe", "unsafe def NAME (n : Nat) : Prop := PROP ∧ NAME (n + 1)"),
  ("where", "def NAME : Prop := go 1\nwhere\n  go (n : Nat) : Prop := n = 1 ∧ PROP"),
  ("letRec", "def NAME : Prop :=\n  let rec go (n : Nat) : Prop := match n with | 0 => PROP | n + 1 => go n\n  go 1"),
  ("field", "structure NAME where\n  ok : PROP"),
  ("default", "structure NAME where\n  p : Prop := PROP"),
  ("class", "class NAME where\n  ok : PROP"),
  ("inductive", "inductive NAME : Prop where\n  | mk (h : PROP) : NAME"),
  ("privateField", "structure NAME where\n  private ok : PROP"),
  ("privateDefault", "structure NAME where\n  private p : Prop := PROP"),
  ("privateMk", "structure NAME where\n  private mk ::\n  ok : PROP"),
  ("privateConstructor", "inductive NAME : Prop where\n  | private mk (h : PROP) : NAME"),
  ("privateClassField", "class NAME where\n  private ok : PROP"),
  ("mutual", "def NAME : Nat → Prop\n  | 0 => True\n  | n + 1 => PROP ∧ NAMEOther n\ndef NAMEOther : Nat → Prop\n  | 0 => True\n  | n + 1 => NAME n")]

-- In every form of a declaration, one that uses another state is reported once, where it
-- is declared, and one that gives the state is not.
-- kukw: tests TRACE_001.ghost_state
run_cmd do
  let mut commands := ""
  let mut expected := []
  for (form, text) in declarationForms do
    for (visibility, modifier) in [("Public", ""), ("Private", "private ")] do
      -- Lean takes no private part of a private declaration.
      if visibility == "Private" && (text.splitOn "private ").length > 1 then continue
      for (name, prop) in [(s!"{form}{visibility}Wrong", "(∀ chosen : Bool, isChosen chosen)"), (s!"{form}{visibility}Right", "(∀ (th : Theory) (b : Bool), isChosen b th)")] do
        -- Each line at the margin starts a declaration, but for the end of one.
        let lines := (text.splitOn "\n").map fun line =>
          if [' ', 'w', 't'].any (line.startsWith ·) && !line.startsWith "theorem" then line else modifier ++ line
        let text := (("\n".intercalate lines).replace "NAME" name).replace "PROP" prop
        commands := commands ++ (if form == "mutual" then s!"mutual\n{text}\nend\n" else s!"{text}\n")
        if name.endsWith "Wrong" then expected := name :: expected
  let source := zzModel "immutable individual chosen : Bool" s!"theory ghost relation isChosen (b : Bool) := b = chosen\n{commands}" "flag b := true"
  let sourceLines := source.splitOn "\n"
  let mut left := expected
  let mut problems := []
  for (text, line) in ← errorsWithLines source do
    let some name := left.find? fun name => text.startsWith s!"'ZzTaken.{name}"
      | problems := s!"unexpected error in line {line}: {text}" :: problems
        continue
    left := left.erase name
    -- A part, such as the field `p` or the definition `go`, is declared in a line of its own.
    let reported := ((text.splitOn "'")[1]!.splitOn ".").getLast!
    unless ((sourceLines[line - 1]?.getD "").splitOn " ").contains reported do
      problems := s!"'{name}' is reported in line {line}, where '{reported}' is not declared" :: problems
  unless left.isEmpty do problems := s!"not reported: {left}" :: problems
  unless problems.isEmpty do throwError (String.intercalate "\n" problems)

-- The names of the components are looked at when `#gen_spec` finishes the model, and a
-- link with a formula reports them also when `#guard_msgs` drops the error there.
-- kukw: tests TRACE_001.component_names
run_cmd do
  let link := "run_cmd do\n  let some mod ← Kukw.currentModel? | return\n  if let some problem := Kukw.VeilNames.problem? mod then Lean.throwError problem"
  let clash := "individual fixed : Bool\nindividual fixed_conc : Bool"
  for (what, expected, state, spec, last) in [
      ("no clash", ([] : List String), "individual fixed : Bool", "#gen_spec\n", link),
      ("a clash", ["fixed_conc"], clash, "#gen_spec\n", ""),
      ("a clash whose error is dropped", ["fixed_conc"], clash, "#guard_msgs (drop all) in\n#gen_spec\n", link),
      ("a clash in a model that is not finished", [], clash, "", "")] do
    let found ← problemsIn ((zzModel state "" "flag b := true" (last := last)).replace "#gen_spec\n" spec)
    unless found == expected do throwError "with {what}, {found} is reported, not {expected}"

/-- Every error of `source`, which is expected to be right, also those of Lean and Veil. -/
meta def errorsIn (source : String) : CommandElabM (List String) :=
  return (← errorsWithLines source).map (·.1)

-- A variable or a component called like a constant of Lean, such as `hash`, is not reported.
-- kukw: tests TRACE_001.ghost_state, TRACE_001.variable_names, TRACE_001.component_names
run_cmd do
  let found ← errorsIn (zzModel "relation id (b : Bool)\nindividual compare : Bool" "" "id b := compare" (parameters := "(hash : Bool)"))
  unless found.isEmpty do throwError "unexpected reports: {found}"
  -- Neither is the state itself, where Lean binds it again, also without `#gen_state`.
  let source := zzModel "individual chosen : Bool\nimmutable individual fixed : Bool\nenum zz_kind = { zz_a, zz_b }" "ghost relation seen (b : Bool) := b = chosen" "chosen := fixed"
    (last := "temporal (only := verify) [always] □ (∀ b : Bool, (⟨ set_flag b ⟩ → ⌜ seen chosen ⌝))")
  for source in [source, source.replace "#gen_state\n" ""] do
    let found ← errorsIn source
    unless found.isEmpty do throwError "unexpected reports for the state: {found}"
  -- Neither is a variable of a command of Lean, where Veil does not write its name.
  let found ← errorsIn (zzModel "individual chosen : Bool"
    "def same (chosen st : Bool) : Bool := chosen == st\ntheorem same_self (st : Bool) : same st st = true := by cases st <;> rfl\nrun_cmd do\n  let st : Nat := 1\n  Lean.logInfo m!\"{st}\"" "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a declaration of Lean: {found}"
  let found ← errorsIn (zzModel "type node\n@[veil_decl] structure ZzMessage (node : Type) where\n  payload : node\nindividual last : ZzMessage Bool" "" "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a type that Veil derives instances for: {found}"
  let found ← errorsIn (zzModel "individual chosen : Bool"
    "elab \"zz_skip\" : tactic => do\n  let st ← Lean.Elab.Tactic.getGoals\n  Lean.Elab.Tactic.setGoals st\n#check fun st : Bool => st" "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a command of Lean: {found}"
  -- Neither is a `def` that gives the state to a ghost relation, or one about a type of the model.
  let found ← errorsIn (zzModel "type node\nimmutable relation low (n : node) (b : Bool)\nimmutable individual chosen : Bool"
    "theory ghost relation isChosen (b : Bool) := b = chosen\ndef same {node : Type} (n m : node) (chosen : Bool) : Prop := n = m ∧ chosen = true" "flag b := true"
    (after := "theorem chosen_eq {node ρ : Type} [DecidableEq node] [Inhabited node] [IsSubReaderOf (Theory node) ρ] (th : ρ) (chosen : Bool) (h : isChosen chosen th) : isChosen chosen th := h"))
  unless found.isEmpty do throwError "unexpected reports for a `def` with the state: {found}"
  -- Neither is a proof that takes the state apart, also where Lean keeps a part of it in a constant of its own.
  let found ← errorsIn (zzModel "immutable individual size : Nat\nimmutable individual big : Nat"
    "theory ghost relation small (n : Nat) := n < size\ntheorem either : (th : Theory) → (n : Nat) → small n th ∨ ¬ small n th\n  | _, 0 => Classical.em _\n  | ⟨size, big⟩, n + 1 => (either ⟨size, big⟩ n).elim (fun _ => Classical.em _) (fun _ => Classical.em _)\ndef pickOne (th : Theory) (n : Nat) : {k : Nat // small k th ∨ ¬ small k th} := by\n  cases th with\n  | mk size big => exact ⟨n, by grind⟩" "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a proof: {found}"
  -- Neither is what Lean or a tactic of Veil writes for something else, such as `hash` for `Hashable.hash`.
  let found ← errorsIn (zzModel "immutable individual hash : Nat\nimmutable individual chosen : Bool"
    "theory ghost relation isChosen (b : Bool) := b = chosen\nstructure ZzMessage where\n  num : Nat\nderiving Hashable\ntheorem either {ρ : Type} [IsSubReaderOf Theory ρ] (th : ρ) (b : Bool) : isChosen b th ∨ ¬ isChosen b th := by\n  veil_solve_wp\ndef own : Prop := isChosen true { hash := 1, chosen := true }" "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a name of something else: {found}"
  -- Neither is a `variable` before the model, or in it before a component of its name.
  for source in ["variable (size : Nat) (x : Fin size)\n" ++ zzModel "param size : Nat" "theory ghost relation small (n : Nat) := n < size" "require small 1\n  flag b := true",
      "variable (st chosen : Bool)\n" ++ zzModel "individual chosen : Bool" "" "flag b := true",
      zzModel "variable (chosen : Bool)\nindividual chosen : Bool" "" "flag b := true" (last := "temporal (only := verify) [always] □ ⌜ flag true ∨ ¬ flag true ⌝")] do
    let found ← errorsIn source
    unless found.isEmpty do throwError "unexpected reports for a `variable`: {found}"
  -- Neither is a local that Lean binds again, because an `if` changes it.
  let found ← errorsIn (zzModel "" "" "let mut x := b\n  if flag b then\n    x := true\n  flag x := true")
  unless found.isEmpty do throwError "unexpected reports for a local: {found}"
  -- Neither is a component called like the next state without a `transition`, or where that state cannot change.
  let found ← errorsIn (zzModel "individual chosen : Bool\nimmutable individual chosen' : Bool" "" "flag b := chosen'")
  unless found.isEmpty do throwError "unexpected reports without a transition: {found}"
  let found ← errorsIn (zzModel "immutable individual fixed : Bool\nimmutable individual fixed' : Bool" "" "flag b := true"
    (after := "transition choose {\n  flag' = flag\n}"))
  unless found.isEmpty do throwError "unexpected reports for a fixed component: {found}"
  -- Neither is one that a `match` binds again, or a parameter of the model.
  let found ← errorsIn (zzModel "param size : Nat"
    "ghost relation low (n : Nat) (x : Fin n) := let y := x.val; match n with | 0 => x.elim0 | m + 1 => x.val < y + size\nghost relation all := ∀ n : Nat, ∀ x : Fin n, low n x"
    "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a `match`: {found}"
  -- Neither is one that is a type.
  let source := (zzModel "" "" "flag b := true").replace "relation flag" "type Format\nrelation known (f : Format)\nrelation flag"
  let found ← errorsIn (source.replace "after_init {" "after_init {\n  known F := false")
  unless found.isEmpty do throwError "unexpected reports for a type: {found}"
