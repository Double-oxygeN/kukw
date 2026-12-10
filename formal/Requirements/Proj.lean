module

public import Kukw.Requirement

/-!
# Requirements: projects

The requirements on how Kukw finds the parts of a project, such as its formal
base, and reads the settings of the project.
-/

/-- Projects: how Kukw finds the parts of a project, such as its formal base, and reads the settings of the project. -/
requirement_area PROJ

/--
Kukw shall find the formal base of a project, its requirements and specs, in the
directory that the setting `formalDir` of a `kukw.config.toml` file at the root
of the project names, and in `formal/` when the file or the setting is missing.
-/
requirement PROJ_001 where
  title := "Read the directory of the formal base from kukw.config.toml"
  formalLevel := .proved
  acceptance
    /-- The directory of the formal base is the directory that `formalDir` in `kukw.config.toml` names, relative to the root of the project, or `formal/` when `kukw.config.toml` or its setting `formalDir` is missing. -/
    criterion formal_dir formalized
    /-- `formalDir` is allowed when it is a path of one or more components separated by `/`, none of which is empty, `.` or `..`, so it is not absolute. -/
    criterion path_form formalized
    /-- The directory of the formal base, resolved without following symbolic links, is strictly below the root of the project. -/
    criterion inside_root formalized
    /-- A key of `kukw.config.toml` other than `formalDir` does not change the directory of the formal base. -/
    criterion unknown_keys_ignored formalized
    /-- For each key of `kukw.config.toml` other than `formalDir`, a `kukw` command that reads the file prints a warning that names the key on standard error, and its exit status does not change. -/
    criterion unknown_keys_warned tested "the output and the exit status are at the boundary of the spec"
    /-- Every `kukw` command that reads the formal base, run at the root of the project, reads `kukw.config.toml` in the working directory only, without a command or an option of its own, reads the formal base from its directory, and names that directory in its messages. -/
    criterion every_command tested "which files a command reads is at the boundary of the spec"
    /-- If `kukw.config.toml` is not valid TOML, or `formalDir` is not a string or not allowed by `path_form`, the command prints on standard error what is wrong, naming `kukw.config.toml`, prints nothing on standard output, and exits with status 1. -/
    criterion invalid_config tested "the output and the exit status are at the boundary of the spec"
    /-- If `formalDir` is set and its directory has no formal base, the command prints on standard error that the directory set by `formalDir` in `kukw.config.toml` has no formal base, prints nothing on standard output, and exits with status 1. -/
    criterion no_formal_base tested "the output and the exit status are at the boundary of the spec"
