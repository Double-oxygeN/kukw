module

public import Veil
public import Kukw.TraceLink
public import Kukw.VeilNames
public import KukwTest.Requirement
public import KukwTest.VeilNames.Linked
public import KukwTest.VeilNames.Record
public import KukwTest.VeilNames.Stand
meta import Kukw.VeilNames
meta import KukwTest.VeilNames.Record

/-!
Tests for `Kukw.VeilNames`, and the model from which its data is recorded.

The model uses each kind of declaration and statement of Veil whose names a model
can take the place of. Every name of its own starts with `zz`, so that none is one
that Veil writes.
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
-- kukw: tests TRACE_001.names_not_hidden
run_cmd do
  unless (← recordedData `ZzModel) == (veilNames, veilVariables) do
    throwError "Kukw/VeilNames/Data.lean is out of date. The lists are:\n{← recordedLists `ZzModel}"

record_veil_names end ZzModel

/-! ## Names that take the place of those that Veil writes -/

/-- A definition that a model exports to a name that Veil writes. -/
@[expose] public def ZzOther.Option.some (_ : Bool) : _root_.Option Bool := _root_.Option.some false

/-- The first components of the names for which the errors of the commands of `source` say that they mean something else, each once. What the commands change is undone. `withEnd` is whether the end of the source counts too. -/
meta def misreadNames (source : String) (withEnd := true) : CommandElabM (List String) := do
  let saved ← get
  let context := Parser.mkInputContext source "<test>"
  let found ← withReader ({ · with fileMap := context.fileMap }) do
    let mut parser : Parser.ModuleParserState := {}
    let mut found := []
    repeat
      let scope := (← get).scopes.head!
      let (command, next, _) := Parser.parseCommand context
        { env := (← getEnv), options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
        parser {}
      parser := next
      if !withEnd && Parser.isTerminalCommand command then break
      for message in (← Tactic.GuardMsgs.runAndCollectMessages command).toList do
        let text ← message.data.toString
        for (start, stop) in [("Veil writes the name '", "' into"), ("in the model ZzTaken, '", "' means "), ("in the model ZzTaken, Veil binds '", "' for"),
            ("the Veil model ZzTaken does not have the action '", "' as"), ("the action '", "' is declared in the Veil model Zz"),
            ("there is a Veil model ", " already"), ("the Veil model ZzTaken has a `", "`, and")] do
          let [_, rest] := text.splitOn start | continue
          found := ((rest.splitOn stop).head!.splitOn ".").head! :: found
      if Parser.isTerminalCommand command then break
    return found
  set saved
  return found.eraseDups

/-- A model with the declarations `state` of its state, the commands `commands` after `#gen_state`, an action with the body `body`, the commands `after`, and the commands `last` after `#gen_spec`. -/
meta def zzModel (state commands body : String) (parameters after last := "") : String :=
  s!"veil module ZzTaken\nrelation flag (b : Bool)\n{state}\n#gen_state\n{commands}\nafter_init \{\n  flag B := false\n}\naction set_flag (b : Bool) {parameters} \{\n  {body}\n}\n{after}\ninvariant [ok] flag true ∨ ¬ flag true\n#gen_spec\n{last}\nend ZzTaken\n"

-- Whatever brings the other declaration or variable there, the name is reported.
-- kukw: tests TRACE_001.names_not_hidden
run_cmd do
  let set := "flag b := true"
  for (what, expected, source) in [
      ("nothing", ([] : List String), zzModel "" "" set),
      ("a state component", ["Option"], zzModel "individual Option : ZzStand" "" set),
      ("a parameter of an action", ["Option"], zzModel "" "" set (parameters := "(Option : Bool)")),
      ("`let`", ["Option"], zzModel "" "" s!"let Option : ZzStand := default\n  {set}"),
      ("a pattern", ["Option"], zzModel "" "" s!"let (Option, other) := ((default : ZzStand), true)\n  {set}"),
      ("`letI` in a ghost relation", ["Veil"], zzModel "" "ghost relation seen (u : ZzStand) := (letI Veil : ZzStand := u; veil_let y := flag true; y = false)" set),
      ("`letI` in a ghost function", ["Veil"], zzModel "" "ghost function seen (u : ZzStand) : Prop := (letI Veil : ZzStand := u; veil_let y := flag true; y = false)" set),
      ("a declaration of the model", ["Option"], zzModel "" "@[reducible] def Option.some (_ : Bool) : _root_.Option Bool := _root_.Option.some false" set),
      ("a declaration that the data does not name", ["Veil"], zzModel "" "@[reducible] def Veil.eqWithoutSubst {α : Type} (_ _ : α) : Prop := False" s!"veil_let y := true\n  {set}"),
      ("a declaration outside the model", ["VeilM"], "@[expose, reducible, wpSimp, actSimp, nextSimp] public def VeilM.assume {m : _root_.Veil.Mode} {ρ σ : Type} (_ : Prop) : _root_.Veil.VeilM m ρ σ PUnit := _root_.Veil.VeilM.assume False\n" ++ zzModel "" "" s!"assume flag true = false\n  {set}"),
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
      ("a quantifier called like the state", ["chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ chosen : Bool, isChosen chosen" set),
      ("a local called like the state that Lean binds again", ["chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation seen := Id.run (do\n  let mut chosen := chosen\n  if flag true then chosen := true\n  return isChosen chosen)" set),
      ("a variable called like the state that a `match` binds again", ["size"], zzModel "immutable individual size : Nat"
        "ghost relation small (n : Nat) := n < size\nghost relation fits (n : Nat) := ∀ size : Fin n, (match n with | 0 => True | m + 1 => small size.val)" set),
      ("a variable called like the state that a tactic binds again", ["chosen"], zzModel "immutable individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen" set
        (last := "temporal (only := verify) [always] □ (∀ chosen : Bool, ⌜ by { induction (0 : Nat) generalizing chosen with | zero => exact isChosen chosen | succ k ih => exact isChosen chosen } ⌝)")),
      ("a quantifier called like a parameter of the model", ["size"], zzModel "param size : Nat"
        "ghost relation small (n : Nat) := n < size\nghost relation all := ∀ size : Nat, small size" set),
      ("a variable called like a parameter of the model that a `match` binds again", ["size"], zzModel "param size : Nat"
        "ghost relation small (n : Nat) := n < size\nghost relation fits (n : Nat) := ∀ size : Fin n, (match n with | 0 => True | m + 1 => small size.val)" set),
      ("a `let` from which Veil takes the field of the state", ["chosen"], zzModel "individual chosen : Bool"
        "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := ∀ field : χ State.Label.chosen, (let chosen := (χ_rep State.Label.chosen).get field; isChosen chosen)" set),
      ("a `let` from which Veil takes a term as the field of the state", ["chosen"], zzModel "individual chosen : Bool"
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
      ("a variable called like the model", ["ZzTaken"], zzModel "" "" set
        (last := "temporal (only := verify) [always] □ (∀ ZzTaken : ZzStand, ⌜ flag true ⌝)")),
      ("`by exact`", ["Veil"], zzModel "" "ghost relation seen (u : ZzStand) := (by exact (letI Veil : ZzStand := u; veil_let y := flag true; y = false))" set),
      ("a variable that Veil binds", ["χ_rep"], zzModel "" "" s!"let χ_rep := fun f => χ_rep f\n  {set}"),
      ("a declaration of what Veil makes for the model", ["ZzTaken"], zzModel "" "@[reducible] def ZzTaken.State.casesOn {α : Sort _} (_ : α) : Prop := True\nghost relation seen := flag true" set),
      ("an exported declaration", ["Option"], zzModel "" "export ZzOther (Option.some)" set)] do
    let found ← misreadNames source
    unless found == expected do
      throwError "with {what}, {found} is reported, not {expected}"

-- A link with a formula does not see a declaration after it, whether Veil rejects it or
-- not, so the end of the file reports it.
-- kukw: tests TRACE_001.no_lost_declaration, TRACE_001.no_program
run_cmd do
  -- What a link does here: `#gen_theorems` does not run in a source that a test elaborates.
  let link := "run_cmd do\n  let some mod := (Veil.localEnv.getState (← Lean.getEnv)).currentModule | return\n  if let some (rejected, name) ← Kukw.VeilNames.rejectedDeclaration? mod then\n    Lean.throwError (Kukw.VeilNames.rejectedMessage mod.name rejected name)\n  Lean.modifyEnv (Kukw.traceLinkExt.addEntry · { requirementId := .anonymous, criterion := .anonymous, decl := `ZzTaken.ok, temporalProof := some #[`ZzTaken.progress._proof] })\n"
  let wrong := "#guard_msgs (drop all) in\naction choose (b : Bool) {\n  flag b := nothing\n}\n"
  let model (last : String) := zzModel "" "" "flag b := true" (last := last)
  for (what, expected, source) in [
      ("no link", ([] : List String), model wrong),
      ("a link", ["choose"], model (link ++ wrong)),
      ("a model that is opened again", ["choose", "ZzTaken"], model link ++ "veil module ZzTaken\nrelation flag (b : Bool)\n#guard_msgs (drop all) in\n#gen_state\naction choose (b : Bool) {\n  flag b := true\n}\nend ZzTaken\n"),
      ("a model of another file that is opened again", ["choose", "ZzLinked"], "veil module ZzLinked\nindividual flag : Bool\n#guard_msgs (drop all) in\n#gen_state\naction choose {\n  flag := true\n}\nend ZzLinked\n"),
      ("a `network` before the link", ["network"], (model link).replace "relation flag" "network\nrelation flag"),
      ("a `network` after the link", ["network"], model (link ++ "network\n")),
      ("a model without an end", ["choose"], (model (link ++ wrong)).replace "end ZzTaken\n" "")] do
    let found ← misreadNames source
    unless found == expected do
      throwError "with {what}, {found} is reported, not {expected}"
  -- When the editor reads the file again, the link itself is still right.
  let found ← misreadNames (model (link ++ wrong)) (withEnd := false)
  unless found.isEmpty do throwError "unexpected reports before the end of the file: {found}"

-- A variable that Veil passes on as an argument takes the place of no function.
-- kukw: tests TRACE_001.names_not_hidden
run_cmd do
  let found ← misreadNames (zzModel "relation id (b : Bool)\nindividual compare : Bool" "" "id b := compare" (parameters := "(hash : Bool)"))
  unless found.isEmpty do throwError "unexpected reports: {found}"
  -- Neither does one that is called like the state, where Veil does not write that name.
  let found ← misreadNames (zzModel "individual chosen : Bool\nimmutable individual fixed : Bool"
    "theory ghost relation same (chosen : Bool) := chosen = fixed\nghost relation all := ∀ chosen : Bool, flag chosen"
    "flag chosen := true" (parameters := "(chosen : Bool)")
    (after := "transition choose (fixed' : Bool) {\n  flag' = flag ∧ chosen' = fixed'\n}")
    (last := "temporal (only := verify) [always] □ ⌜ ∀ chosen : Bool, flag chosen → flag chosen ⌝"))
  unless found.isEmpty do throwError "unexpected reports for the state: {found}"
  -- Neither does a local that Lean binds again, because an `if` changes it.
  for name in ["x", "st", "chosen"] do
    let found ← misreadNames (zzModel "individual chosen : Bool" ""
      s!"let mut {name} := b\n  if flag b then\n    {name} := true\n  flag {name} := true")
    unless found.isEmpty do throwError "unexpected reports for the local {name}: {found}"
  -- Neither does a component called like the next state without a `transition`, or where that state cannot change.
  let found ← misreadNames (zzModel "individual chosen : Bool\nimmutable individual chosen' : Bool" "" "flag b := chosen'")
  unless found.isEmpty do throwError "unexpected reports without a transition: {found}"
  let found ← misreadNames (zzModel "immutable individual fixed : Bool\nimmutable individual fixed' : Bool" "" "flag b := true"
    (after := "transition choose {\n  flag' = flag ∧ fixed = fixed'\n}"))
  unless found.isEmpty do throwError "unexpected reports for a fixed component: {found}"
  -- Neither does the state in a formula, outside a quantifier of the same name, or a `let` with another value.
  let found ← misreadNames (zzModel "individual chosen : Bool"
    "ghost relation isChosen (b : Bool) := b = chosen\nghost relation all := (let chosen := !chosen; isChosen chosen)" "flag b := true"
    (last := "temporal (only := verify) [always] □ ((∀ chosen : Bool, (⟨ set_flag chosen ⟩ → ⌜ flag true ⌝)) ∧ ⌜ isChosen chosen ⌝)"))
  unless found.isEmpty do throwError "unexpected reports outside the quantifier: {found}"
  -- Neither does one that a `match` binds again, or a parameter of the model.
  let found ← misreadNames (zzModel "param size : Nat"
    "ghost relation low (n : Nat) (x : Fin n) := let y := x.val; match n with | 0 => x.elim0 | m + 1 => x.val < y + size\nghost relation all := ∀ n : Nat, ∀ x : Fin n, low n x"
    "flag b := true")
  unless found.isEmpty do throwError "unexpected reports for a `match`: {found}"
  -- Neither does one that is a type.
  let source := (zzModel "" "" "flag b := true").replace "relation flag" "type Format\nrelation known (f : Format)\nrelation flag"
  let found ← misreadNames (source.replace "after_init {" "after_init {\n  known F := false")
  unless found.isEmpty do throwError "unexpected reports for a type: {found}"
