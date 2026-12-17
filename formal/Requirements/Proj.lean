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
    /-- When a `kukw` command that reads the formal base is run at the root of a project whose `kukw.config.toml` sets `formalDir` to a path that it accepts as the value of `formalDir`, Kukw shall read the formal base from the directory that `formalDir` names, relative to the root of the project. -/
    criterion reads_formal_dir formalized
      when "a `kukw` command that reads the formal base is run at the root of a project whose `kukw.config.toml` sets `formalDir` to a path that it accepts as the value of `formalDir`"
      shall "read the formal base from the directory that `formalDir` names, relative to the root of the project"
    /-- When a `kukw` command that reads the formal base is run at the root of a project without `kukw.config.toml`, or without `formalDir` in it, Kukw shall read the formal base from `formal/`. -/
    criterion default_dir formalized
      when "a `kukw` command that reads the formal base is run at the root of a project without `kukw.config.toml`, or without `formalDir` in it"
      shall "read the formal base from `formal/`"
    /-- Kukw shall accept as the value of `formalDir` a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`. -/
    criterion accepts_path formalized
      shall "accept as the value of `formalDir` a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`"
    /-- If the value of `formalDir` is not a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`, such as a value that is not a string, an absolute path, or a path with an empty component, `.` or `..`, Kukw shall report an error. -/
    criterion rejects_other_path formalized
      if "the value of `formalDir` is not a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`, such as a value that is not a string, an absolute path, or a path with an empty component, `.` or `..`"
      shall "report an error"
    /-- If a `kukw` command reads `kukw.config.toml`, and it is not valid TOML or the value of `formalDir` is not a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`, Kukw shall print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1. -/
    criterion invalid_config tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads `kukw.config.toml`, and it is not valid TOML or the value of `formalDir` is not a string that is a path of one or more components separated by `/`, none of which is empty, `.` or `..`"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- Kukw shall read the formal base only from a directory strictly below the root of the project. -/
    criterion inside_root formalized
      shall "read the formal base only from a directory strictly below the root of the project"
    /-- If a `kukw` command that reads the formal base is run, and the directory of the formal base, or a directory between it and the root of the project, is a symbolic link, Kukw shall not read the formal base, and report as the symbolic link the first such directory on the way down from the root. -/
    criterion no_symlink formalized
      if "a `kukw` command that reads the formal base is run, and the directory of the formal base, or a directory between it and the root of the project, is a symbolic link"
      shall "not read the formal base, and report as the symbolic link the first such directory on the way down from the root"
    /-- If a `kukw` command that reads the formal base is run, and the directory of the formal base, or a directory between it and the root of the project, is a symbolic link, Kukw shall print on standard error that it does not read the formal base through a symbolic link, naming the first such directory on the way down from the root, print nothing on standard output, and exit with status 1. -/
    criterion symlink_rejected tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command that reads the formal base is run, and the directory of the formal base, or a directory between it and the root of the project, is a symbolic link"
      shall "print on standard error that it does not read the formal base through a symbolic link, naming the first such directory on the way down from the root, print nothing on standard output, and exit with status 1"
    /-- If a `kukw` command that reads the formal base is run, `formalDir` is set, neither its directory nor a directory between it and the root of the project is a symbolic link, and its directory has no formal base, Kukw shall print on standard error that the directory set by `formalDir` in `kukw.config.toml` has no formal base, print nothing on standard output, and exit with status 1. -/
    criterion no_formal_base tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command that reads the formal base is run, `formalDir` is set, neither its directory nor a directory between it and the root of the project is a symbolic link, and its directory has no formal base"
      shall "print on standard error that the directory set by `formalDir` in `kukw.config.toml` has no formal base, print nothing on standard output, and exit with status 1"
    /-- While `kukw.config.toml` has a key other than `formalDir`, Kukw shall read the formal base from the same directory as without that key. -/
    criterion unknown_keys_ignored formalized
      while "`kukw.config.toml` has a key other than `formalDir`"
      shall "read the formal base from the same directory as without that key"
    /-- If a `kukw` command reads `kukw.config.toml` and it has a key that Kukw does not know, such as a key other than `formalDir` and `code`, Kukw shall print a warning that names the key on standard error, without changing its exit status. -/
    criterion unknown_keys_warned tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads `kukw.config.toml` and it has a key that Kukw does not know, such as a key other than `formalDir` and `code`"
      shall "print a warning that names the key on standard error, without changing its exit status"
    /-- When a `kukw` command that reads the formal base is run at the root of a project, Kukw shall read `kukw.config.toml` in the working directory only, without a command or an option of its own, read the formal base from its directory, and name that directory in its messages. -/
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
    /-- Kukw shall accept as `code` an array of tables, each with `files`, an array of patterns that it accepts as patterns with at least one that does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace. -/
    criterion accepts_code formalized
      shall "accept as `code` an array of tables, each with `files`, an array of patterns that it accepts as patterns with at least one that does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace"
    /-- If `code` is not an array of tables, each with `files`, an array of patterns that it accepts as patterns with at least one that does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace, such as when a table has a pattern that it does not accept, only patterns that start with `!`, or a `lineComment` that is empty or has whitespace, Kukw shall report an error. -/
    criterion rejects_other_code formalized
      if "`code` is not an array of tables, each with `files`, an array of patterns that it accepts as patterns with at least one that does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace, such as when a table has a pattern that it does not accept, only patterns that start with `!`, or a `lineComment` that is empty or has whitespace"
      shall "report an error"
    /-- Kukw shall accept as a pattern a string that may start with `!`, followed by one or more components separated by `/`, none of which is empty, `.` or `..`. -/
    criterion accepts_pattern formalized
      shall "accept as a pattern a string that may start with `!`, followed by one or more components separated by `/`, none of which is empty, `.` or `..`"
    /-- If a pattern is not a string that may start with `!`, followed by one or more components separated by `/`, none of which is empty, `.` or `..`, such as an absolute path, or a path with an empty component, `.` or `..`, Kukw shall report an error. -/
    criterion rejects_other_pattern formalized
      if "a pattern is not a string that may start with `!`, followed by one or more components separated by `/`, none of which is empty, `.` or `..`, such as an absolute path, or a path with an empty component, `.` or `..`"
      shall "report an error"
    /-- Kukw shall match, in a component of a pattern, `*` with any sequence of characters other than `/`, a component that is exactly `**` with zero or more components, and every other character with itself, so that `?`, `[...]` and `{...}` have no special meaning. -/
    criterion matching formalized
      shall "match, in a component of a pattern, `*` with any sequence of characters other than `/`, a component that is exactly `**` with zero or more components, and every other character with itself, so that `?`, `[...]` and `{...}` have no special meaning"
    /-- Kukw shall match a component that starts with `.` only with a component of a pattern that itself starts with `.`, so that `*` and `**` do not match it. -/
    criterion hidden formalized
      shall "match a component that starts with `.` only with a component of a pattern that itself starts with `.`, so that `*` and `**` do not match it"
    /-- Kukw shall select a file for an entry of `code` when its path matches a pattern of the entry that does not start with `!` and no pattern of the entry that starts with `!`, whatever the order of the patterns. -/
    criterion selects formalized
      shall "select a file for an entry of `code` when its path matches a pattern of the entry that does not start with `!` and no pattern of the entry that starts with `!`, whatever the order of the patterns"
    /-- When a `kukw` command that reads the files of the implementation and the tests is run, Kukw shall read the regular files below the root of the project that an entry of `code` selects, except the files in the directory of the formal base, each with the line comment of the entries that select it. -/
    criterion matched_files formalized
      when "a `kukw` command that reads the files of the implementation and the tests is run"
      shall "read the regular files below the root of the project that an entry of `code` selects, except the files in the directory of the formal base, each with the line comment of the entries that select it"
    /-- If entries of `code` with different line comments select one file, Kukw shall report an error. -/
    criterion one_line_comment formalized
      if "entries of `code` with different line comments select one file"
      shall "report an error"
    /-- When a `kukw` command reads the files of the implementation and the tests of a project without `kukw.config.toml`, or without `code` in it, Kukw shall read no files. -/
    criterion not_set formalized
      when "a `kukw` command reads the files of the implementation and the tests of a project without `kukw.config.toml`, or without `code` in it"
      shall "read no files"
    /-- When a `kukw` command that reads the files of the implementation and the tests is run, Kukw shall not follow symbolic links. -/
    criterion no_symlinks tested "the file system is at the boundary of the spec"
      when "a `kukw` command that reads the files of the implementation and the tests is run"
      shall "not follow symbolic links"
    /-- If a `kukw` command reads `kukw.config.toml`, and `code` or one of its patterns is not accepted, Kukw shall print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1. -/
    criterion invalid_code tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads `kukw.config.toml`, and `code` or one of its patterns is not accepted"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- If a `kukw` command reads the files of the implementation and the tests, and entries of `code` with different line comments select one file, Kukw shall print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1. -/
    criterion ambiguous_line_comment tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads the files of the implementation and the tests, and entries of `code` with different line comments select one file"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- If a `kukw` command reads the files of the implementation and the tests, and a pattern that does not start with `!` matches no file, or a pattern that starts with `!` excludes no file that a pattern of its own entry without `!` matches, Kukw shall print a warning that names the pattern on standard error, without changing its exit status. -/
    criterion no_match_warned tested "the output and the exit status are at the boundary of the spec"
      if "a `kukw` command reads the files of the implementation and the tests, and a pattern that does not start with `!` matches no file, or a pattern that starts with `!` excludes no file that a pattern of its own entry without `!` matches"
      shall "print a warning that names the pattern on standard error, without changing its exit status"
