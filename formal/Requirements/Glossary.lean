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

glossary_term used_id where
  display := "in use"
  definition := "said of the ID of a requirement: a requirement is declared with it, or it is withdrawn"

glossary_term veil_property where
  display := "property of a Veil model"
  definition := "an `invariant` or a `safety` property of a Veil model"

glossary_term temporal_property where
  display := "temporal property of a Veil model"
  definition := "a property of the runs of a Veil model, declared with `temporal` and written as a formula of Veil's linear temporal logic"

glossary_term linked_temporal_property where
  display := "linked temporal property"
  definition := "said of an acceptance criterion: a {temporal_property} that a spec links to the criterion with `formalizes` and its formula, inside the Veil model"

glossary_term linked_property where
  display := "linked property"
  definition := "said of an acceptance criterion: a {veil_property} that a spec links to the criterion with `formalizes`, inside the Veil model"
