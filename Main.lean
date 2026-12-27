module

import Kukw.Cli

/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 :=
  Kukw.Cli.main args
