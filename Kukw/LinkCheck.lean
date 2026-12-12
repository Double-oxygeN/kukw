module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck

/-!
# Checking the links to acceptance criteria

`Kukw.LinkCheck.check` finds every acceptance criterion marked `formalized`
that no spec links to with `formalizes`, among the requirements and the specs of
an environment, and checks the `kukw:` comments of the implementation and the
tests with `Kukw.TraceCommentCheck.check`, which also finds the criteria marked
`tested` that no test links to. `kukw check-links` runs it on the formal base of
a project and the files that `code` in `kukw.config.toml` names.
-/

public section

namespace Kukw.LinkCheck

open Lean

-- kukw: implements TRACE_003; follows CriterionLinks.unlinked
/--
The criteria among `criteria` that are marked `formalized` and whose full names
are not among `linked`, in the order of `criteria`.
-/
def unlinkedCriteria (criteria : Array Criterion) (linked : NameSet) : Array Criterion :=
  criteria.filter fun c => c.mark == some .formalized && !linked.contains c.fullName

/-- What `check` found. -/
structure Result where
  /-- The number of criteria marked `formalized`. -/
  formalizedCount : Nat := 0
  /-- The criteria marked `formalized` that no spec links to. -/
  unlinked : Array Criterion := #[]
  /-- What the check of the trace link comments of the implementation and the tests found. -/
  comments : TraceCommentCheck.Result := {}
  deriving Repr, Inhabited

/-- Whether the check passed: no criterion marked `formalized` is linked by no spec, and the check of the comments passed. -/
def Result.isOk (result : Result) : Bool :=
  result.unlinked.isEmpty && result.comments.isOk

-- kukw: implements TRACE_003, TRACE_005
/--
Checks the links to the criteria of the requirements declared in `env`, and the
trace link comments of the files `files` of the implementation and the tests,
which is `none` when `code` in `kukw.config.toml` is missing or empty.
-/
def check (env : Environment) (files : Option (Array TraceCommentCheck.CodeFile)) : Result :=
  let all := Kukw.criteria env
  let linked := (traceLinks env).foldl (fun set link => set.insert link.criterion) ({} : NameSet)
  { formalizedCount := (all.filter (·.mark == some .formalized)).size
    unlinked := unlinkedCriteria all linked
    comments := TraceCommentCheck.check env files }

-- kukw: implements TRACE_003, TRACE_005
/-- The report of `result`, in lines of text: that of the criteria to be formalized, then that of the comments. -/
def Result.report (result : Result) : String := Id.run do
  let criteria := if result.formalizedCount == 1 then "criterion" else "criteria"
  let mut lines := #[s!"Checked the links to {result.formalizedCount} {criteria} marked formalized."]
  for c in result.unlinked do
    lines := lines.push s!"error: {c.fullName} is marked formalized, but no spec links to it with `formalizes`"
  lines := lines ++ result.comments.lines
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.LinkCheck

end
