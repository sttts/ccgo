import Lean

open Lean

private def isCoreModule (name : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake, `LeanIR, `Leanc].any (·.isPrefixOf name)

private partial def collectDeclarations (source target : Environment) (name : Name)
    (selected : Std.HashMap Name ConstantInfo) : Std.HashMap Name ConstantInfo := Id.run do
  if (target.toKernelEnv.find? name).isSome || selected.contains name then return selected
  let some info := source.find? name | return selected
  let mut selected := selected.insert name info
  for dependency in info.getUsedConstantsAsSet do
    selected := collectDeclarations source target dependency selected
  if let .inductInfo family := info then
    for member in family.all do
      selected := collectDeclarations source target member selected
    for constructor in family.ctors do
      selected := collectDeclarations source target constructor selected
  return selected

/-- Replay actual dependency proof bodies against the browser SDK, not theorem stubs. -/
def main (args : List String) : IO Unit := do
  let [sdk] := args | throw <| IO.userError "Expected the pinned browser SDK directory."
  let source ← importModules #[{module := `Mathlib}] {} (level := .private)
  let originalPath ← searchPathRef.get
  let target ← try
    searchPathRef.set [System.FilePath.mk sdk]
    importModules #[{module := `Lean}, {module := `Lake}] {} (level := .exported)
  finally searchPathRef.set originalPath
  let mut selected := {}
  for (name, _) in source.constants.map₁ do
    if let some index := source.getModuleIdxFor? name then
      if !isCoreModule source.header.moduleNames[index.toNat]! then
        selected := collectDeclarations source target name selected
  if selected.isEmpty then throw <| IO.userError "No Mathlib declarations were selected for SDK verification."
  IO.println s!"Checking {selected.size} Mathlib/dependency declarations and required private helpers against the pinned browser SDK."
  discard <| target.replay selected
  IO.println "Mathlib proof-body replay against the pinned browser SDK passed."

  -- Read the actual browser-facing files and compare their types and transparent values.
  let wire ← try
    searchPathRef.set (System.FilePath.mk sdk :: originalPath)
    importModules #[{module := `Mathlib}] {} (level := .exported)
  finally searchPathRef.set originalPath
  let mut exports := {}
  for (name, info) in wire.constants.map₁ do
    if let some index := wire.getModuleIdxFor? name then
      if !isCoreModule wire.header.moduleNames[index.toNat]! then
        let some original := source.find? name
          | throw <| IO.userError s!"Unexpected browser declaration: {name}"
        unless info.type == original.type && info.levelParams == original.levelParams do
          throw <| IO.userError s!"Browser declaration type differs from checked source: {name}"
        if let .defnInfo value := info then
          unless original.value? == some value.value do
            throw <| IO.userError s!"Browser definition differs from checked source: {name}"
        exports := collectDeclarations wire target name exports
  discard <| target.replay exports
  IO.println s!"Checked {exports.size} browser-facing declarations against their source and the pinned SDK."
