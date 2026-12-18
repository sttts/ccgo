import Lean

open Lean

/-- Choose a logical serialization address with room below the 32-bit boundary. -/
partial def serializationSeed (name : Name) (counter : Nat := 0) : Name :=
  let seed := Name.str name s!"ccgo_serialized_{counter}"
  if seed.hash.toUInt32.toNat < 0x10000000 then seed
  else serializationSeed name (counter + 1)

def main (args : List String) : IO Unit := do
  let [source, output, setupFile] := args
    | throw <| IO.userError "Expected source, output and Lake module setup paths."
  let output := System.FilePath.mk output
  let setup ← ModuleSetup.load setupFile
  let input ← IO.FS.readFile source
  unsafe enableInitializersExecution
  let some env ← Elab.runFrontend input {} source setup.name 0 (some output)
      (jsonOutput := true) (setup? := some setup)
    | throw <| IO.userError "Module failed Lean's frontend and kernel checks."

  -- Only the arbitrary mmap seed changes; Lean checks and exports the same declarations.
  let levels : Array OLeanLevel := if env.header.isModule then #[.exported, .server, .private] else #[.private]
  let parts ← levels.mapM fun level => do
    let file := if env.header.isModule then level.adjustFileName output else output
    return (file, ← mkModuleData env level)
  let seed := serializationSeed setup.name
  saveModuleDataParts seed parts
  discard <| readModuleDataParts (parts.map (·.1))
  IO.println s!"Serialized {setup.name} with safe logical address seed {seed} (kernel checking enabled)."
