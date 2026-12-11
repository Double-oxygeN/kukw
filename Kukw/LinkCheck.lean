module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic

/-!
# Checking the links to acceptance criteria

`Kukw.LinkCheck.check` finds every acceptance criterion marked `formalized`
that no spec links to with `formalizes`, among the requirements and the specs of
an environment. `kukw check-links` runs it on the formal base of a project.

Criteria marked `tested` are not checked here: the links of tests are comments,
which the check of the `kukw:` comments reads.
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
  deriving Repr, Inhabited

/-- Whether the check passed. -/
def Result.isOk (result : Result) : Bool :=
  result.unlinked.isEmpty

-- kukw: implements TRACE_003
/-- Checks the links to the criteria of the requirements declared in `env`. -/
def check (env : Environment) : Result :=
  let all := Kukw.criteria env
  let linked := (traceLinks env).foldl (fun set link => set.insert link.criterion) ({} : NameSet)
  { formalizedCount := (all.filter (·.mark == some .formalized)).size
    unlinked := unlinkedCriteria all linked }

-- kukw: implements TRACE_003
/-- The report of `result`, in lines of text. -/
def Result.report (result : Result) : String := Id.run do
  let criteria := if result.formalizedCount == 1 then "criterion" else "criteria"
  let mut lines := #[s!"Checked the links to {result.formalizedCount} {criteria} marked formalized."]
  for c in result.unlinked do
    lines := lines.push s!"error: {c.fullName} is marked formalized, but no spec links to it with `formalizes`"
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.LinkCheck

end
