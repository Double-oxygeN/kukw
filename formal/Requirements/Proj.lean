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
    /-- When `kukw.config.toml` sets `formalDir` to a valid path, the `kukw` commands read the formal base from that directory, relative to the root of the project. -/
    criterion reads_formal_dir formalized
      when "a `kukw` command that reads the formal base is run at the root of a project whose `kukw.config.toml` sets `formalDir` to a path that it accepts as the value of `formalDir`"
      shall "read the formal base from the directory that `formalDir` names, relative to the root of the project"
    /-- Without `kukw.config.toml`, or without `formalDir` in it, the `kukw` commands read the formal base from `formal/`. -/
    criterion default_dir formalized
      when "a `kukw` command that reads the formal base is run at the root of a project without `kukw.config.toml`, or without `formalDir` in it"
      shall "read the formal base from `formal/`"
    /-- `formalDir` is a relative path of one or more components separated by `/`, none of which is empty, `.` or `..`. -/
    criterion accepts_path formalized
      shall "accept as the value of `formalDir` a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`"
    /-- A value of `formalDir` that is not a string, is an absolute path, or has an empty component, `.` or `..`, is an error. -/
    criterion rejects_other_path formalized
      if "the value of `formalDir` is not a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`, such as a value that is not a string, an absolute path, or a path with an empty component, `.` or `..`"
      shall "report an error"
    /-- If `kukw.config.toml` is not valid TOML, or its `formalDir` is not a valid path, a `kukw` command says what is wrong, naming the file, and exits with status 1. -/
    criterion invalid_config tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads `kukw.config.toml`, and it is not valid TOML or the value of `formalDir` is not a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- Kukw reads the formal base only from a directory strictly below the root of the project. -/
    criterion inside_root formalized
      shall "read the formal base only from a directory strictly below the root of the project"
    /-- Kukw does not read the formal base through a symbolic link, and reports the first symbolic link on the way down from the root. -/
    criterion no_symlink formalized
      if "a `kukw` command that reads the formal base is run, and the directory of the formal base, or a directory between it and the root of the project, is a symbolic link"
      shall "not read the formal base, and report as the symbolic link the first such directory on the way down from the root"
    /-- When the way to the formal base goes through a symbolic link, a `kukw` command says so, naming the first symbolic link on the way down from the root, and exits with status 1. -/
    criterion symlink_rejected tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command that reads the formal base is run, and the directory of the formal base, or a directory between it and the root of the project, is a symbolic link"
      shall "print on standard error that it does not read the formal base through a symbolic link, naming the first such directory on the way down from the root, print nothing on standard output, and exit with status 1"
    /-- If the directory that `formalDir` sets has no formal base, and no symbolic link lies on the way to it, a `kukw` command says so and exits with status 1. -/
    criterion no_formal_base tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command that reads the formal base is run, `formalDir` is set, neither its directory nor a directory between it and the root of the project is a symbolic link, and its directory has no formal base"
      shall "print on standard error that the directory set by `formalDir` in `kukw.config.toml` has no formal base, print nothing on standard output, and exit with status 1"
    /-- Keys of `kukw.config.toml` other than `formalDir` do not change the directory of the formal base. -/
    criterion unknown_keys_ignored formalized
      while "`kukw.config.toml` has a key other than `formalDir`"
      shall "read the formal base from the same directory as without that key"
    /-- A `kukw` command warns on standard error about each key of `kukw.config.toml` that Kukw does not know, without changing its exit status. -/
    criterion unknown_keys_warned tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads `kukw.config.toml` and it has a key that Kukw does not know, such as a key other than `formalDir` and `code`"
      shall "print a warning that names the key on standard error, without changing its exit status"
    /-- Every `kukw` command that reads the formal base reads `kukw.config.toml` in the working directory only, reads the formal base from the directory it sets, and names that directory in its messages. -/
    criterion every_command tested "which files a command reads is at the boundary of the spec"
      when "a `kukw` command that reads the formal base is run at the root of a project"
      shall "read `kukw.config.toml` in the working directory only, without a command or an option of its own, read the formal base from its directory, and name that directory in its messages"

/--
Kukw shall read the files of the implementation and the tests of a project, and
the line comment of each, from the setting `code` of `kukw.config.toml`, which
names the files with glob patterns relative to the root of the project.
-/
requirement PROJ_002 where
  title := "Read the files of the implementation and the tests from kukw.config.toml"
  formalLevel := .proved
  acceptance
    /-- `code` is an array of tables, each with `files`, a list of patterns of which at least one does not start with `!`, and `lineComment`, a string without whitespace that is not empty. -/
    criterion accepts_code formalized
      shall "accept as `code` an array of tables, each with `files`, an array of patterns that it accepts as patterns with at least one that does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace"
    /-- A `code` of another form, such as an entry whose patterns all start with `!` or whose `lineComment` has whitespace, is an error. -/
    criterion rejects_other_code formalized
      if "`code` is not an array of tables, each with `files`, an array of patterns that it accepts as patterns with at least one that does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace, such as when a table has a pattern that it does not accept, only patterns that start with `!`, or a `lineComment` that is empty or has whitespace"
      shall "report an error"
    /-- A pattern may start with `!`, followed by a relative path of one or more components separated by `/`, none of which is empty, `.` or `..`. -/
    criterion accepts_pattern formalized
      shall "accept as a pattern a string that may start with `!`, followed by one or more components separated by `/`, none of which is empty, `.` or `..`"
    /-- A pattern that is an absolute path, or that has an empty component, `.` or `..`, is an error. -/
    criterion rejects_other_pattern formalized
      if "a pattern is not a string that may start with `!`, followed by one or more components separated by `/`, none of which is empty, `.` or `..`, such as an absolute path, or a path with an empty component, `.` or `..`"
      shall "report an error"
    /-- In a pattern, `*` matches any characters within a component, a component `**` matches any number of components, and every other character matches itself. -/
    criterion matching formalized
      shall "match, in a component of a pattern, `*` with any sequence of characters other than `/`, a component that is exactly `**` with zero or more components, and every other character with itself, so that `?`, `[...]` and `{...}` have no special meaning"
    /-- `*` and `**` do not match a component that starts with `.`: only a component of a pattern that starts with `.` does. -/
    criterion hidden formalized
      shall "match a component that starts with `.` only with a component of a pattern that itself starts with `.`, so that `*` and `**` do not match it"
    /-- An entry of `code` selects a file that one of its patterns without `!` matches and none of its patterns with `!` matches, whatever their order. -/
    criterion selects formalized
      shall "select a file for an entry of `code` when its path matches a pattern of the entry that does not start with `!` and no pattern of the entry that starts with `!`, whatever the order of the patterns"
    /-- Kukw reads the regular files below the root of the project that an entry of `code` selects, outside the formal base, each with the line comment of its entries. -/
    criterion matched_files formalized
      when "a `kukw` command that reads the files of the implementation and the tests is run"
      shall "read the regular files below the root of the project that an entry of `code` selects, except the files in the directory of the formal base, each with the line comment of the entries that select it"
    /-- A file that entries with different line comments select is an error. -/
    criterion one_line_comment formalized
      if "entries of `code` with different line comments select one file"
      shall "report an error"
    /-- Without `kukw.config.toml`, or without `code` in it, Kukw reads no files of the implementation and the tests. -/
    criterion not_set formalized
      when "a `kukw` command reads the files of the implementation and the tests of a project without `kukw.config.toml`, or without `code` in it"
      shall "read no files"
    /-- Kukw does not follow symbolic links when it reads the files of the implementation and the tests. -/
    criterion no_symlinks tested "the file system is at the boundary of the spec"
      when "a `kukw` command that reads the files of the implementation and the tests is run"
      shall "not follow symbolic links"
    /-- If `code` or one of its patterns has another form, a `kukw` command that reads `kukw.config.toml` says what is wrong, naming the file, and exits with status 1. -/
    criterion invalid_code tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads `kukw.config.toml`, and `code` or one of its patterns is not accepted"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- If entries with different line comments select one file, a `kukw` command that reads the files says so, naming `kukw.config.toml`, and exits with status 1. -/
    criterion ambiguous_line_comment tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads the files of the implementation and the tests, and entries of `code` with different line comments select one file"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- A `kukw` command that reads the files warns about each pattern that matches no file, or that excludes no file of its entry, without changing its exit status. -/
    criterion no_match_warned tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads the files of the implementation and the tests, and a pattern that does not start with `!` matches no file, or a pattern that starts with `!` excludes no file that a pattern of its own entry without `!` matches"
      shall "print a warning that names the pattern on standard error, without changing its exit status"
