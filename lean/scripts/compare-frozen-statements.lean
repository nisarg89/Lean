import Lean

/-! Compare frozen declarations in separately loaded Lean environments. -/

open Lean

structure FrozenComparison where
  challenge_module : String
  solution_module : String
  theorem_names : List String
  solution_only : List String
  frozen_definitions : List String
  frozen_inductives : Option (List String)
  deriving FromJson

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected a frozen comparator configuration path")
  let spec : FrozenComparison ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile path))))
  let inductives := spec.frozen_inductives.getD []
  let names := spec.theorem_names ++ spec.solution_only ++ spec.frozen_definitions ++ inductives
  unless !spec.theorem_names.isEmpty &&
      names.length == names.eraseDups.length && spec.challenge_module != spec.solution_module do
    throw (IO.userError "Invalid or overlapping frozen comparison declarations")
  initSearchPath (← findSysroot)
  let challenge ← importModules (loadExts := false) #[{ module := spec.challenge_module.toName }] {}
  let solution ← importModules (loadExts := false) #[{ module := spec.solution_module.toName }] {}
  for name in spec.theorem_names ++ spec.frozen_definitions do
    let some expected := challenge.find? name.toName | throw (IO.userError s!"Missing challenge declaration {name}")
    let some actual := solution.find? name.toName | throw (IO.userError s!"Missing solution declaration {name}")
    unless expected.levelParams == actual.levelParams && expected.type.eqv actual.type do
      throw (IO.userError s!"Different elaborated types for {name}\n{expected.type}\n{actual.type}")
    if spec.theorem_names.contains name then
      unless expected.isTheorem && actual.isTheorem do
        throw (IO.userError s!"Expected theorem declarations for {name}")
    else
      match expected, actual with
      | .defnInfo a, .defnInfo b =>
        unless a.value.eqv b.value do
          throw (IO.userError s!"Different interpreting definition for {name}")
      | _, _ => throw (IO.userError s!"Expected definitions for {name}")
  for name in inductives do
    match challenge.find? name.toName, solution.find? name.toName with
    | some (.inductInfo a), some (.inductInfo b) =>
      unless a.levelParams == b.levelParams && a.type.eqv b.type &&
          a.numParams == b.numParams && a.numIndices == b.numIndices && a.ctors == b.ctors do
        throw (IO.userError s!"Different inductive declaration for {name}")
      for ctor in a.ctors do
        match challenge.find? ctor, solution.find? ctor with
        | some (.ctorInfo c), some (.ctorInfo d) =>
          unless c.levelParams == d.levelParams && c.type.eqv d.type &&
              c.numParams == d.numParams && c.numFields == d.numFields do
            throw (IO.userError s!"Different constructor type for {ctor}")
        | _, _ => throw (IO.userError s!"Expected constructor declaration for {ctor}")
    | _, _ => throw (IO.userError s!"Expected inductive declarations for {name}")
  for name in spec.solution_only do
    let some actual := solution.find? name.toName | throw (IO.userError s!"Missing solution declaration {name}")
    unless actual.isTheorem && !challenge.contains name.toName do
      throw (IO.userError s!"Incorrect solution-only membership for {name}")
  IO.println s!"Matched {spec.theorem_names.length} frozen theorem types and {spec.frozen_definitions.length} interpreting definitions."
  unless inductives.isEmpty do
    IO.println s!"Matched {inductives.length} inductive declarations and their constructors."
  unless spec.solution_only.isEmpty do
    IO.println s!"Confirmed solution-only results ({spec.solution_only.length}). See the separate axiom audit."
