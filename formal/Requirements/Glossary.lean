module

public import Kukw.Requirement

/-!
# Requirements: the glossary

The terms of Kukw's own requirements, each defined once. The modules of the
areas import this module, and it imports none of them.
-/

glossary_term blank where
  definition := "empty, or only spaces, tabs and line breaks"

glossary_term plain_path where
  display := "plain path"
  definition := "one or more components separated by `/`, none of which is empty, `.` or `..`"
