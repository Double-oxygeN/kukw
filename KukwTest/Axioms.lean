module

import all Kukw
import all Kukw.AxiomCheck
import all Kukw.Cli
import all Kukw.CodeFiles
import all Kukw.Config
import all Kukw.FollowedDeclarations
import all Kukw.FormalBaseDir
import all Kukw.LinkCheck
import all Kukw.LinkRange
import all Kukw.MissingLinks
import all Kukw.NextId
import all Kukw.OLeanHeader
import all Kukw.Requirement
import all Kukw.Requirement.Basic
import all Kukw.RequirementView
import all Kukw.TraceComment
import all Kukw.TraceCommentCheck
import all Kukw.TraceLink
import all Kukw.TraceLink.Basic
import all Kukw.VeilCheck
import all Kukw.VeilDeclarations
import all Kukw.VeilModel
import all Kukw.VeilNames
import all Kukw.VeilNames.Data
import all Kukw.VeilState
import all Kukw.Version
import all KukwTest.AxiomCheck
import all KukwTest.CodeFiles
import all KukwTest.Config
import all KukwTest.FollowedDeclarations
import all KukwTest.FormalBaseDir
import all KukwTest.LinkCheck
import all KukwTest.LinkRange
import all KukwTest.MissingLinks
import all KukwTest.NextId
import all KukwTest.OLeanHeader
import all KukwTest.Requirement
import all KukwTest.Requirement.Basic
import all KukwTest.RequirementView
import all KukwTest.TraceComment
import all KukwTest.TraceCommentCheck
import all KukwTest.TraceLink
import all KukwTest.TraceLink.Imported
import all KukwTest.VeilNames
import all KukwTest.VeilNames.Record
import all KukwTest.Version
meta import Lean
meta import Kukw.AxiomCheck

/-!
Checks the axioms of Kukw's own implementation and tests, as the rules for
specs and proofs in `CONTRIBUTING.md` state. It is not a test of a requirement:
`kukw check-axioms` checks the formal base of a project, not this package.

* No declaration of `Kukw` depends on an axiom other than Lean's standard ones
  (`propext`, `Classical.choice`, `Quot.sound`), so none depends on `sorryAx`.
  This includes `Kukw.Cli`, the `kukw` command, which `Main.lean` only runs:
  a module of a library cannot import `Main`, the root of an executable.
* No declaration of `KukwTest` depends on another axiom either, except the
  theorems of the Veil model `TrustedTest` in `KukwTest.AxiomCheck`, which
  depend on `sorryAx` so that the check of `sorryAx` is tested. They are named
  here, so that the check fails both when another declaration depends on
  `sorryAx` and when they no longer do, such as when the axioms of imported
  proofs could not be read.

This module imports every module of `Kukw` and `KukwTest` with `import all`, so
that it reads the proofs of their private declarations too, and checks below
that it does.
-/

open Lean Elab Command

/-- Lean's standard axioms, on which every declaration may depend. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations of the tests that depend on `sorryAx` on purpose. -/
meta def expectedWithSorry : List Name :=
  [`TrustedTest.initializer_r_excluded, `TrustedTest.keep_r_excluded,
    `TrustedTest.always._proof, `TrustedTest.progress._proof]

/-- Whether the module `mod` belongs to the implementation: `Kukw`, or a module below it. -/
meta def isImplementation (mod : Name) : Bool :=
  (`Kukw).isPrefixOf mod

/-- Whether the module `mod` belongs to the tests: a module below `KukwTest`. -/
meta def isTest (mod : Name) : Bool :=
  (`KukwTest).isPrefixOf mod

/-- The modules of the Lean files below the directory `root / dir`, named from `dir` down, such as `Kukw.Requirement.Basic`. -/
meta def modulesIn (root : System.FilePath) (dir : String) : IO (Array Name) := do
  let mut modules := #[]
  for file in ← (root / dir).walkDir do
    unless file.extension == some "lean" do continue
    let some rel := (file.withExtension "").toString.dropPrefix? root.toString
      | throw <| .userError s!"unexpected path {file}"
    modules := modules.push <| (rel.toString.splitOn System.FilePath.pathSeparator.toString).foldl
      (fun n c => if c.isEmpty then n else .str n c) .anonymous
  return modules

-- Every module of `Kukw` and `KukwTest` is imported with `import all`, so that
-- its declarations are checked.
run_cmd do
  let some root := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "cannot find the root of the package from {← getFileName}"
  let env ← getEnv
  for mod in #[`Kukw] ++ (← modulesIn root "Kukw") ++ (← modulesIn root "KukwTest") do
    unless mod == env.mainModule || env.imports.any (fun i => i.module == mod && i.importAll) do
      throwError "{env.mainModule} does not import {mod} with `import all`, so the axioms of its declarations are not checked"

-- The axioms of the implementation and the tests.
run_cmd do
  let env := (← getEnv).setExporting false
  let mut problems : Array String := #[]
  let mut withSorry : Array Name := #[]
  for (decl, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless isImplementation mod || isTest mod do continue
    let others := (Kukw.AxiomCheck.axiomsOf env decl).filter (!standardAxioms.contains ·)
    if others.isEmpty then continue
    if isTest mod && others == #[``sorryAx] then
      withSorry := withSorry.push decl
    else
      problems := problems.push s!"{privateToUserName decl} in {mod} depends on {others.toList}"
  unless problems.isEmpty do
    throwError "declarations depend on axioms other than Lean's standard ones:\n{"\n".intercalate problems.toList}"
  let sorted := (withSorry.map privateToUserName).qsort Name.lt
  unless sorted.toList == expectedWithSorry do
    throwError "the declarations of the tests that depend on sorryAx are {sorted.toList}, not {expectedWithSorry}"
