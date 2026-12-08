module

import Kukw.Version
meta import Kukw.Version

/-!
Tests for `Kukw.version`.
-/

-- `Kukw.version` starts with `MAJOR.MINOR.PATCH`, where each part is a non-empty number.
#guard
  let core := (Kukw.version.splitOn "-").head!
  let parts := core.splitOn "."
  parts.length == 3 && parts.all (fun part => !part.isEmpty && part.all Char.isDigit)
