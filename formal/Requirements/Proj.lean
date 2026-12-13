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
    /-- A value of `formalDir` that is not a string is an error. -/
    criterion string_value formalized
    /-- The directory of the formal base that Kukw reads is strictly below the root of the project. -/
    criterion inside_root formalized
    /-- Kukw reads the directory of the formal base only when neither it nor a directory between it and the root of the project is a symbolic link. Otherwise, the symbolic link that Kukw finds is the first such directory on the way down from the root. -/
    criterion no_symlink formalized
    /-- A key of `kukw.config.toml` other than `formalDir` does not change the directory of the formal base. -/
    criterion unknown_keys_ignored formalized
    /-- For each key of `kukw.config.toml` that Kukw does not know, such as a key other than `formalDir` and `code`, a `kukw` command that reads the file prints a warning that names the key on standard error, and its exit status does not change. -/
    criterion unknown_keys_warned tested "the output and the exit status are at the boundary of the spec"
    /-- Every `kukw` command that reads the formal base, run at the root of the project, reads `kukw.config.toml` in the working directory only, without a command or an option of its own, reads the formal base from its directory, and names that directory in its messages. -/
    criterion every_command tested "which files a command reads is at the boundary of the spec"
    /-- If `kukw.config.toml` is not valid TOML, or `formalDir` is an error by `string_value` or `path_form`, the command prints on standard error what is wrong, naming `kukw.config.toml`, prints nothing on standard output, and exits with status 1. -/
    criterion invalid_config tested "the output and the exit status are at the boundary of the spec"
    /-- If `formalDir` is set, neither its directory nor a directory between it and the root of the project is a symbolic link, and its directory has no formal base, the command prints on standard error that the directory set by `formalDir` in `kukw.config.toml` has no formal base, prints nothing on standard output, and exits with status 1. -/
    criterion no_formal_base tested "the output and the exit status are at the boundary of the spec"
    /-- If Kukw does not read the directory of the formal base because of a symbolic link, as `no_symlink` states, the command prints on standard error that it does not read the formal base through a symbolic link, naming the link that `no_symlink` finds, prints nothing on standard output, and exits with status 1. -/
    criterion symlink_rejected tested "the output and the exit status are at the boundary of the spec"

/--
Kukw shall read the files of the implementation and the tests of a project, and
the line comment of each, from the setting `code` of `kukw.config.toml`, which
names the files with glob patterns relative to the root of the project.
-/
requirement PROJ_002 where
  title := "Read the files of the implementation and the tests from kukw.config.toml"
  formalLevel := .proved
  acceptance
    /-- `code` is an array of tables. Each table has `files`, an array of patterns with at least one pattern that does not start with `!`, and `lineComment`, a non-empty string without whitespace. -/
    criterion entries formalized
    /-- A pattern may start with `!`, which excludes files. The rest of the pattern is one or more components separated by `/`, none of which is empty, `.` or `..`, so it is not absolute. In a component, `*` matches any sequence of characters other than `/`, and a component that is exactly `**` matches zero or more components. Every other character matches itself, so `?`, `[...]` and `{...}` have no special meaning. -/
    criterion pattern_form formalized
    /-- `*` and `**` do not match a component that starts with `.`. Only a pattern component that itself starts with `.` matches such a component, so Kukw does not read `.git` or `.lake` unless a pattern names them. -/
    criterion hidden formalized
    /-- An entry of `code` selects a file when its path matches a pattern of the entry without `!`, and matches no pattern of the entry with `!`. The order of the patterns does not matter, and a pattern with `!` excludes files only from its own entry. -/
    criterion excluded formalized
    /-- Kukw reads the regular files below the root of the project that an entry selects, except the files in the directory of the formal base. It reads each file with the line comment of the entries that select it. -/
    criterion matched_files formalized
    /-- A file that entries with different line comments select is an error. -/
    criterion one_line_comment formalized
    /-- Kukw does not follow symbolic links. -/
    criterion no_symlinks tested "the file system is at the boundary of the spec"
    /-- For each pattern without `!` that matches no file, and each pattern with `!` that excludes no file that a pattern of its own entry without `!` matches, a `kukw` command that reads the files, such as `kukw check-links`, prints a warning that names the pattern on standard error, and its exit status does not change. -/
    criterion no_match_warned tested "the output and the exit status are at the boundary of the spec"
    /-- If `code` does not have the form of `entries`, or a pattern does not have the form of `pattern_form`, every `kukw` command that reads `kukw.config.toml` prints on standard error what is wrong, naming `kukw.config.toml`, prints nothing on standard output, and exits with status 1. A command that reads the files does the same for the error of `one_line_comment`. -/
    criterion invalid_code tested "the output and the exit status are at the boundary of the spec"
    /-- If `kukw.config.toml` or `code` is missing, Kukw reads no files. -/
    criterion not_set formalized
