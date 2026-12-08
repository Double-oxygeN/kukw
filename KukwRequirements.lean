module

public import Kukw.Requirement

/-!
# Kukw's own requirements

The clarified requirements of Kukw itself, in the format of
[decision 0002](docs/decisions/0002-write-requirements-as-lean-declarations.md).

Each requirement area has one module, `KukwRequirements/<Area>.lean`, which
declares the area with `requirement_area` and then its requirements with
`requirement`. Every area module is imported here.
-/
