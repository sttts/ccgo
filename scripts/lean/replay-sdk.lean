import Lean
import Lake

open Lean

private partial def collectDeclarations (owned : Std.HashMap Name ConstantInfo)
    (core target : Environment) (name : Name)
    (selected : Std.HashMap Name ConstantInfo) : Std.HashMap Name ConstantInfo := Id.run do
  if (target.toKernelEnv.find? name).isSome || selected.contains name then return selected
  let some info := owned[name]? <|> core.toKernelEnv.find? name | return selected
  let mut selected := selected.insert name info
  for dependency in info.getUsedConstantsAsSet do
    selected := collectDeclarations owned core target dependency selected
  if let .inductInfo family := info then
    for member in family.all do
      selected := collectDeclarations owned core target member selected
    for constructor in family.ctors do
      selected := collectDeclarations owned core target constructor selected
  return selected

private unsafe def checkModule (core : Environment) (sdk : System.FilePath)
    (name : Name) : IO (Array CompactedRegion) := do
  let file ← findOLean name
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (original, _) := parts.back?
    | throw <| IO.userError s!"No module data for {name}"
  let some (exported, _) := parts[0]?
    | throw <| IO.userError s!"No public module data for {name}"
  let owned := original.constants.foldl (fun map info => map.insert info.name info) ({} : Std.HashMap Name ConstantInfo)

  -- Import-only modules have no proof bodies; verify that their exports are empty too.
  if owned.isEmpty then
    unless exported.constants.isEmpty do
      throw <| IO.userError s!"Missing private declarations for {name}"
    IO.println s!"Checked import-only module {name}."
    return parts.map (·.2)

  -- Only dependency exports are assumptions; the module's actual bodies go to the kernel.
  let originalPath ← searchPathRef.get
  let target ← try
    searchPathRef.set (sdk :: originalPath)
    importModules original.imports {} (level := .exported)
  finally searchPathRef.set originalPath
  try
    let mut selected := {}
    for (name, _) in owned do
      selected := collectDeclarations owned core target name selected
    discard <| target.replay selected

    -- Check the packaged declarations separately, including erased theorem signatures.
    let mut exports := {}
    for info in exported.constants do
      let some original := owned[info.name]?
        | throw <| IO.userError s!"Unexpected browser declaration: {info.name}"
      unless info.type == original.type && info.levelParams == original.levelParams do
        throw <| IO.userError s!"Browser declaration type differs from checked source: {info.name}"
      if let .defnInfo value := info then
        unless original.value? == some value.value do
          throw <| IO.userError s!"Browser definition differs from checked source: {info.name}"
      exports := exports.insert info.name info
    discard <| target.replay exports
    IO.println s!"Checked {name}: {owned.size} private/source declarations, {exports.size} browser exports."
  finally target.freeRegions
  return parts.map (·.2)

/-- Bound memory to one module's bodies plus its public dependencies. -/
unsafe def runSDKChecks (args : List String) : Elab.Command.CommandElabM Unit := do
  let sdk :: modules := args
    | throwError "Expected the pinned browser SDK directory and modules."
  if modules.isEmpty then throwError "No modules selected for SDK verification."
  let core ← getEnv
  liftM (m := IO) do
    for module in modules do
      let regions ← try checkModule core (.mk sdk) module.toName
        catch error => throw <| IO.userError s!"SDK kernel audit failed for {module}:\n{error}"
      -- checkModule has released all declaration references before returning these regions.
      for region in regions do region.free
