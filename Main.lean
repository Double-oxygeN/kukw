module

import Kukw.Version

/-- The usage message of the `kukw` command. -/
def usage : String := "usage: kukw --version"

/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"kukw {Kukw.version}"
    return 0
  | _ =>
    IO.eprintln usage
    return 1
