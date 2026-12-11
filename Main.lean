module

import Kukw.Cli

-- kukw: implements REQ_001, TRACE_003, CHECK_001
/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 :=
  Kukw.Cli.main args
