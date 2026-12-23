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

glossary_term formal_base where
  display := "formal base"
  definition := "the clarified requirements and the specs of a project, which are built as a Lean package of their own"

glossary_term requirement_modules where
  display := "modules of the requirements"
  definition := "the root module `Requirements` of the {formal_base}, and every module that it imports, directly or through other modules"

glossary_term spec_modules where
  display := "modules of the specs"
  definition := "the root module `Specs` of the {formal_base}, and every module that it imports, directly or through other modules, when the directory of the {formal_base} has the file `Specs.lean`, and no module otherwise"
