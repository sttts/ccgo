module

import Lean
import Lake

open Lean

private def sameQuotKind : QuotKind → QuotKind → Bool
  | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
  | _, _ => false

private def sameInfo : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .quotInfo a, .quotInfo b => a.toConstantVal == b.toConstantVal && sameQuotKind a.kind b.kind
  | .inductInfo a, .inductInfo b =>
    a.toConstantVal == b.toConstantVal && a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

private def readParts (file : System.FilePath) : IO (Array (ModuleData × CompactedRegion)) := do
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  readModuleDataParts files

private def frontendChanges (reference : System.FilePath) : IO NameSet := do
  let nativeParts ← readParts (← findOLean `Lean.Shell)
  let browserParts ← readParts reference
  let some (native, _) := nativeParts.back? | throw <| IO.userError "Missing native Shell metadata."
  let some (browser, _) := browserParts.back? | throw <| IO.userError "Missing pinned Shell reference metadata."
  let natives := native.constants.foldl (fun map info => map.insert info.name info) ({} : Std.HashMap Name ConstantInfo)
  let browsers := browser.constants.foldl (fun map info => map.insert info.name info) ({} : Std.HashMap Name ConstantInfo)
  let mut changed : NameSet := {}
  for (name, info) in natives do
    unless (browsers[name]?.map (sameInfo info)).getD false do changed := changed.insert name
  for (name, _) in browsers do
    unless natives.contains name do changed := changed.insert name
  return changed

private def checkExport (info original : ConstantInfo) : IO Unit := do
  unless info.toConstantVal == original.toConstantVal do
    throw <| IO.userError s!"Browser declaration type differs from checked source: {info.name}"

  -- Lean may hide a declaration body behind an axiom with the same signature and safety.
  let abstracted := match info with
    | .axiomInfo value => value.isUnsafe == original.isUnsafe
    | _ => false
  unless sameInfo info original || abstracted do
    throw <| IO.userError s!"Browser declaration differs from checked source: {info.name}"

private unsafe def checkModule (changed : NameSet)
    (name : Name) : IO (Array CompactedRegion) := do
  let file ← findOLean name
  let parts ← readParts file
  let some (original, _) := parts.back?
    | throw <| IO.userError s!"No module data for {name}"
  let some (exported, _) := parts[0]?
    | throw <| IO.userError s!"No public module data for {name}"
  let owned := original.constants.foldl (fun map info => map.insert info.name info) ({} : Std.HashMap Name ConstantInfo)
  for info in original.constants do
    for dependency in info.getUsedConstantsAsSet do
      if changed.contains dependency then
        throw <| IO.userError s!"{info.name} uses a changed browser frontend declaration: {dependency}"

  -- Import-only modules have no proof bodies; verify that their exports are empty too.
  if owned.isEmpty then
    unless exported.constants.isEmpty do
      throw <| IO.userError s!"Missing private declarations for {name}"
    IO.println s!"Checked import-only module {name}."
    return parts.map (·.2)

  -- Proof bodies need private dependency implementations, just as their original elaboration did.
  let target ← importModules original.imports {} (level := .private)
  try
    discard <| target.replay owned

    -- Check Lean's public view against the kernel-checked source, preserving module abstraction.
    for info in exported.constants do
      let some original := owned[info.name]?
        | throw <| IO.userError s!"Unexpected browser declaration: {info.name}"
      checkExport info original
    IO.println s!"Checked {name}: {owned.size} private/source declarations, {exported.constants.size} browser exports."
  finally target.freeRegions
  return parts.map (·.2)

/-- Check one module at a time and release its dependency context before the next. -/
unsafe def runSDKChecks (args : List String) : IO Unit := do
  let reference :: modules := args
    | throw <| IO.userError "Expected the pinned frontend reference and modules."
  if modules.isEmpty then throw <| IO.userError "No modules selected for SDK verification."
  let changed ← frontendChanges (.mk reference)
  for module in modules do
    let regions ← try checkModule changed module.toName
      catch error => throw <| IO.userError s!"SDK kernel audit failed for {module}:\n{error}"
    -- checkModule has released all declaration references before returning these regions.
    for region in regions do region.free
