module

public import Kukw.TraceLink
public import Requirements.Trace

/-!
# Spec: what a declaration of the formal base is

What the checks of Kukw tell apart among the declarations of a formal base.
`VeilProperty` and `TemporalProperty` represent terms. The specs of the checks
share these types: `FormalBases`, and `SpecLinks` for what a link links.

Which declaration is what is at the boundary of the specs
(`TRACE_005.reads_formal_base`).
-/

public section

namespace DeclarationKinds

/-- What a declaration of the formal base is, as the checks see it. -/
inductive Kind where
  /-- A theorem. -/
  | theorem
  /-- A property of a Veil model. -/
  | property
  /-- A temporal property of a Veil model. -/
  | temporal
  /-- A trusted invariant of a Veil model, which `checks` accepts as it does a property. -/
  | trustedInvariant
  /-- Any other declaration, such as a definition or an action of a Veil model. -/
  | other
  deriving DecidableEq

/-- A property of a Veil model, as the checks see it. -/
abbrev VeilProperty := { k : Kind // k = .property }

/-- A temporal property of a Veil model, as the checks see it. -/
abbrev TemporalProperty := { k : Kind // k = .temporal }

end DeclarationKinds

end

section
open DeclarationKinds

formalizes veil_property with VeilProperty
formalizes temporal_property with TemporalProperty

end
