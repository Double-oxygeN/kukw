module

public import Kukw.Requirement
public import Requirements.Glossary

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
  acceptance
    /-- When `kukw.config.toml` sets `formalDir` to a valid path, the `kukw` commands read the formal base from that directory, relative to the root of the project. -/
    criterion reads_formal_dir proved
      when "a `kukw` command that reads the {formal_base} is run at the root of a project whose `kukw.config.toml` sets `formalDir` to a path that it accepts as the value of `formalDir`"
      shall "take the directory that `formalDir` names, relative to the root of the project, as the {formal_base_dir}, and read the {formal_base} from it"
    /-- Without `kukw.config.toml`, or without `formalDir` in it, the `kukw` commands read the formal base from `formal/`. -/
    criterion default_dir proved
      when "a `kukw` command that reads the {formal_base} is run at the root of a project without `kukw.config.toml`, or without `formalDir` in it"
      shall "take `formal/` as the {formal_base_dir}, and read the {formal_base} from it"
    /-- `formalDir` is a relative path of one or more components separated by `/`, none of which is empty, `.` or `..`. -/
    criterion accepts_path proved
      shall "accept as the value of `formalDir` a string that is a {plain_path}"
    /-- A value of `formalDir` that is not a string, is an absolute path, or has an empty component, `.` or `..`, is an error. -/
    criterion rejects_other_path proved
      if "the value of `formalDir` is not a string that is a {plain_path}, such as a value that is not a string, an absolute path, or a path with an empty component, `.` or `..`"
      shall "report an error"
    /-- If `kukw.config.toml` is not valid TOML, or its `formalDir` is not a valid path, a `kukw` command says what is wrong, naming the file, and exits with status 1. -/
    criterion invalid_config tested
      if "a `kukw` command reads `kukw.config.toml`, and it is not valid TOML or the value of `formalDir` is not a string that is a {plain_path}"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- If `kukw.config.toml` exists and cannot be read, a `kukw` command says so, naming the file, and why, and exits with status 1. -/
    criterion unreadable_config tested
      if "a `kukw` command that reads the {formal_base} is run with arguments that it accepts, and `kukw.config.toml` in the working directory exists and cannot be read, such as a file without the permission to read it, or one that is not valid UTF-8"
      shall "print on standard error that it cannot read `kukw.config.toml` and why, print nothing on standard output, and exit with status 1"
    /-- Kukw reads the formal base only from a directory strictly below the root of the project. -/
    criterion inside_root proved
      shall "read the {formal_base} only from a {formal_base_dir} that is strictly below the root of the project"
    /-- Kukw does not read the formal base through a symbolic link, and a symbolic link that it reports is the first one on the way down from the root. -/
    criterion no_symlink proved
      if "a `kukw` command that reads the {formal_base} is run, and the {formal_base_dir}, or a directory between it and the root of the project, is a symbolic link"
      shall "not read the {formal_base}, and, when it reports a symbolic link, name the first such directory on the way down from the root"
    /-- When the way to the formal base goes through a symbolic link, a `kukw` command says so, naming the first symbolic link on the way down from the root, and exits with status 1. -/
    criterion symlink_rejected tested
      if "a `kukw` command that reads the {formal_base} is run with arguments that it accepts, and the {formal_base_dir}, or a directory between it and the root of the project, is a symbolic link"
      shall "print on standard error that it does not read the {formal_base} through a symbolic link, naming the first such directory on the way down from the root, or the error that another criterion states, such as `PROJ_002.invalid_code`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- If the directory that `formalDir` sets has no formal base, and no symbolic link lies on the way to it, a `kukw` command says so and exits with status 1. -/
    criterion no_formal_base tested
      if "a `kukw` command that reads the {formal_base} is run with arguments that it accepts, `formalDir` is set, neither the {formal_base_dir} nor a directory between it and the root of the project is a symbolic link, and the {formal_base_dir} has no {formal_base}"
      shall "print on standard error that the directory set by `formalDir` in `kukw.config.toml` has no {formal_base}, or the error that another criterion states, such as `PROJ_002.invalid_code`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- Run where `formalDir` is not set and `formal/` has no formal base, such as in `formal/` itself, a `kukw` command says that it is to be run at the root of the project, and exits with status 1. -/
    criterion no_default_base tested
      if "a `kukw` command that reads the {formal_base} is run with arguments that it accepts where `formalDir` is not set, and `formal/` in the working directory is not a symbolic link and has no {formal_base}, such as in `formal/` itself"
      shall "print on standard error that it is to be run at the root of the project, or the error that another criterion states, such as `PROJ_002.invalid_code`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- Keys of `kukw.config.toml` other than `formalDir` do not change the directory of the formal base. -/
    criterion unknown_keys_ignored proved
      while "`kukw.config.toml` has a key other than `formalDir`"
      shall "take the same directory as the {formal_base_dir} as without that key"
    /-- A `kukw` command warns on standard error about each key of `kukw.config.toml` that Kukw does not know, without changing its exit status. -/
    criterion unknown_keys_warned tested
      if "a `kukw` command reads `kukw.config.toml` and it has a key that Kukw does not know, such as a key other than `formalDir` and `code`"
      shall "print a warning that names the key on standard error, without changing its exit status"
    /-- Every `kukw` command that reads the formal base reads `kukw.config.toml` in the working directory only, reads the formal base from the directory it sets, and names that directory in its messages. -/
    criterion every_command tested
      when "a `kukw` command that reads the {formal_base} is run at the root of a project"
      shall "read `kukw.config.toml` in the working directory only, without a command or an option of its own, read the {formal_base} from the {formal_base_dir}, and name this directory in its messages"

/--
Kukw shall read the files of the implementation and the tests of a project, and
the line comment of each, from the setting `code` of `kukw.config.toml`, which
names the files with glob patterns relative to the root of the project.
-/
requirement PROJ_002 where
  title := "Read the files of the implementation and the tests from kukw.config.toml"
  acceptance
    /-- `code` is an array of tables, each with `files`, a list of patterns of which at least one does not start with `!`, and `lineComment`, a string without whitespace that is not empty. -/
    criterion accepts_code proved
      shall "accept as `code` an array of tables, each with `files`, an array of strings, each of which it accepts as a {code_pattern} and at least one of which does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace"
    /-- A `code` of another form, such as an entry whose patterns all start with `!` or whose `lineComment` has whitespace, is an error. -/
    criterion rejects_other_code proved
      if "`code` is not an array of tables, each with `files`, an array of strings, each of which it accepts as a {code_pattern} and at least one of which does not start with `!`, and `lineComment`, a string that is not empty and has no whitespace, such as when `files` of a table has a string that it does not accept as a {code_pattern}, or only strings that start with `!`, or when a `lineComment` is empty or has whitespace"
      shall "report an error"
    /-- A pattern may start with `!`, followed by a relative path of one or more components separated by `/`, none of which is empty, `.` or `..`. -/
    criterion accepts_pattern proved
      shall "accept as a {code_pattern} a string that may start with `!`, followed by a {plain_path}"
    /-- A pattern that is an absolute path, or that has an empty component, `.` or `..`, is an error. -/
    criterion rejects_other_pattern proved
      if "a {code_pattern} is not a string that may start with `!`, followed by a {plain_path}, such as an absolute path, or a path with an empty component, `.` or `..`"
      shall "report an error"
    /-- In a pattern, `*` matches any characters within a component, a component `**` matches any number of components, and every other character matches itself. -/
    criterion matching proved
      shall "match, in a {code_pattern_component}, `*` with any sequence of characters other than `/` and every other character with itself, but match a {code_pattern_component} that is exactly `**` with zero or more components of a path, so that `?`, `[...]` and `\{...}` have no special meaning"
    /-- `*` and `**` do not match a component that starts with `.`: only a component of a pattern that starts with `.` does. -/
    criterion hidden proved
      shall "match a component of a path that starts with `.` only with a {code_pattern_component} that itself starts with `.`, so that `*` and `**` do not match it"
    /-- An entry of `code` selects a file that one of its patterns without `!` matches and none of its patterns with `!` matches, whatever their order. -/
    criterion selects proved
      shall "select a file for an {code_entry} when its path matches a {code_pattern} of the entry that does not start with `!` and no {code_pattern} of the entry that starts with `!`, whatever their order"
    /-- Kukw reads the regular files below the root of the project that an entry of `code` selects, outside the formal base, each with the line comment of its entries. -/
    criterion matched_files proved
      when "a `kukw` command that reads the files of the implementation and the tests is run"
      shall "read the regular files below the root of the project that an {code_entry} selects, except the files in the {formal_base_dir}, each with the line comment of the entries that select it"
    /-- A file that entries with different line comments select is an error. -/
    criterion one_line_comment proved
      if "more than one {code_entry} selects one file, and their line comments differ"
      shall "report an error"
    /-- Without `kukw.config.toml`, or without `code` in it, Kukw reads no files of the implementation and the tests. -/
    criterion not_set proved
      when "a `kukw` command reads the files of the implementation and the tests of a project without `kukw.config.toml`, or without `code` in it"
      shall "read no files"
    /-- Without `code`, a `kukw` command that reads the files says that it read no comments, and why. -/
    criterion not_set_reported tested
      when "a `kukw` command reads the files of the implementation and the tests of a project without `kukw.config.toml`, or without `code` in it"
      shall "say in its output that it read no {trace_link_comment} because `code` is not set"
    /-- Kukw does not follow symbolic links when it reads the files of the implementation and the tests. -/
    criterion no_symlinks tested
      when "a `kukw` command that reads the files of the implementation and the tests is run"
      shall "not follow symbolic links"
    /-- If `code` or one of its patterns has another form, a `kukw` command that reads `kukw.config.toml` says what is wrong, naming the file, and exits with status 1. -/
    criterion invalid_code tested
      if "a `kukw` command reads `kukw.config.toml`, and `code` or a {code_pattern} in it is not accepted"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, print nothing on standard output, and exit with status 1"
    /-- If entries with different line comments select one file, a `kukw` command that reads the files says so, naming `kukw.config.toml`, and exits with status 1. -/
    criterion ambiguous_line_comment tested
      if "a `kukw` command reads the files of the implementation and the tests, more than one {code_entry} selects one file, and their line comments differ"
      shall "print on standard error what is wrong, naming `kukw.config.toml`, or the error that another criterion states, such as `PROJ_001.no_default_base`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- If a directory in which a pattern of `code` may match a file, or that such a pattern matches itself, cannot be searched, a `kukw` command that reads the files says so, and why, and exits with status 1. -/
    criterion unsearchable_directory tested
      if "a `kukw` command that reads the files of the implementation and the tests is run with arguments that it accepts, and a directory of the project outside the {formal_base_dir}, in which or below which a {code_pattern} of `code` that does not start with `!` may match a file, or whose own path such a {code_pattern} matches, cannot be searched, such as one without the permission to read it"
      shall "print on standard error that it cannot search the files that `code` in `kukw.config.toml` names and why, or the error that another criterion states, such as `PROJ_001.no_default_base`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- A `kukw` command that reads the files warns about each pattern that matches no file, or that excludes no file of its entry, without changing its exit status. -/
    criterion no_match_warned tested
      if "a `kukw` command reads the files of the implementation and the tests, no error that another criterion states, such as `ambiguous_line_comment` or `unsearchable_directory`, stops it before it has determined which files to read, and a {code_pattern} that does not start with `!` matches no file, or a {code_pattern} that starts with `!` excludes no file that a {code_pattern} of its own entry without `!` matches"
      shall "print a warning that names the {code_pattern} on standard error, without changing its exit status"
    /-- If a file cannot be read or is not valid UTF-8, a `kukw` command that reads the files names it, says why, and exits with status 1. -/
    criterion unreadable_file tested
      if "a `kukw` command reads the files of the implementation and the tests, and one of them cannot be read, or is not valid UTF-8"
      shall "print on standard error which file and why, or the error that another criterion states, such as `PROJ_003.not_built`, when that applies too, print nothing on standard output, and exit with status 1"

/--
Every `kukw` command that reads the formal base of a project shall read it as it
was last built, and say in the same way why it cannot read it.
-/
requirement PROJ_003 where
  title := "Read the formal base as it was last built"
  acceptance
    /-- A `kukw` command reads the formal base as it was last built, without building it. -/
    criterion reads_last_build tested
      when "a `kukw` command that reads the {formal_base} is run at the root of a project with arguments that it accepts"
      shall "read the modules of the {formal_base} that it reads as they were last built, and not build them"
    /-- Before the formal base is built, a `kukw` command says that it is not built and that `lake build` in its directory builds it, and exits with status 1. -/
    criterion not_built tested
      if "a `kukw` command that reads the {formal_base} is run at the root of a project with arguments that it accepts, and a module that it reads has no build, such as before the first `lake build`"
      shall "print on standard error, as its only error, that the {formal_base} is not built and that it is built with `lake build` in the {formal_base_dir}, or the error that another criterion states, such as `lean_version` or `other_reason`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- If the formal base was last built with another Lean version than `kukw`, a `kukw` command names both versions, as far as it can read them, says that they must match, and exits with status 1. -/
    criterion lean_version tested
      if "a `kukw` command that reads the {formal_base} is run at the root of a project with arguments that it accepts, and a module that it reads was last built with another Lean version than `kukw`"
      shall "print on standard error, as its only error, the Lean version of `kukw`, the one that the module was built with, or that it is another one that `kukw` cannot read from the build, and that they must match, or the error that another criterion states, such as `not_built` or `other_reason`, when that applies too, print nothing on standard output, and exit with status 1"
    /-- If the formal base cannot be read for another reason, such as a wrong `lakefile.toml`, a `kukw` command says why, and exits with status 1. -/
    criterion other_reason tested
      if "a `kukw` command that reads the {formal_base} is run at the root of a project with arguments that it accepts, and the {formal_base} cannot be read for another reason than those that `not_built` and `lean_version` state, such as a `lakefile.toml` that is not valid"
      shall "print the reason on standard error, or the error that another criterion states, such as `not_built`, when that applies too, print nothing on standard output, and exit with status 1"
