import Lean
import Lean.Replay

/-! Rebuild all local declarations in the kernel over an environment
containing only Init, Std and their dependencies. No project modules in the base. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Conjugacy}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let localName := fun n => (`Conjugacy).isPrefixOf n
  if base.header.moduleNames.any localName then
    throw <| IO.userError "contaminated base"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut helpers : Array Name := #[]
  let mut files := 0
  for m in env.header.moduleNames do
    if !localName m && !base.header.moduleNames.contains m then throw <| IO.userError s!"unexpected dependency {m}"
  let mut thms := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if localName m then
      files := files + 1
      IO.println s!"Replay input {m} ({d.constants.size} entries)"
      for ci in d.constants do
        if (ci.isPartial && ci.name.toString.endsWith "._unsafe_rec") ||
            (ci.isUnsafe && ci.name.toString.endsWith ".ctorIdx._impl") then
          helpers := helpers.push ci.name
          IO.println s!"Compiler auxiliary absent from replay environment: {ci.name}"
          continue
        if ci.isUnsafe || ci.isPartial || base.contains ci.name then
          throw <| IO.userError s!"refusing to skip {ci.name}"
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"local axiom {ci.name}"
        if let some old := decls[ci.name]? then
          match old, ci with
          | .thmInfo x, .thmInfo y =>
            unless x.type == y.type && x.value == y.value && x.all == y.all &&
              x.levelParams == y.levelParams do
              throw <| IO.userError s!"conflicting theorem {ci.name}"
            IO.println s!"Identical theorem repeated in sibling modules: {ci.name}"
          | _, _ => throw <| IO.userError s!"duplicate declaration {ci.name}"
        else
          if let .thmInfo _ := ci then thms := thms + 1
          decls := decls.insert ci.name ci
  if thms == 0 then throw <| IO.userError "missing proofs"
  let checked ← base.toKernelEnv.replay decls
  for n in helpers do
    if (checked.find? n).isSome then throw <| IO.userError s!"compiler code present: {n}"
  for (name, _) in decls do
    unless (checked.find? name).isSome do
      throw <| IO.userError s!"not replayed: {name}"
  IO.println s!"PASS kernel replay of {files} modules, {decls.size} declarations, {thms} theorem declarations"
