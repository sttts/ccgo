/-
Copyright (c) 2025 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in web/LEAN-LICENSE.txt.
Position-query glue adapted from Lean.Shell in the pinned browser runtime.
-/
import Lean.Elab.Frontend
import Lean.Server.Completion
import Lean.Server.InfoUtils
import Lean.Widget.InteractiveGoal
import Lean.Widget.InteractiveDiagnostic

open Lean
namespace CCGo.Editor

private structure CommandInfo where
  stx : Syntax
  tree : Elab.InfoTree

private structure Run where
  fileMap : FileMap
  env : Environment
  commands : Array CommandInfo

private structure Completions where
  fileMap : FileMap
  pos : String.Pos.Raw
  command : CommandInfo
  items : Array Lsp.ResolvableCompletionItem

private initialize lastRun : IO.Ref (Option Run) ← IO.mkRef none
private initialize lastCompletions : IO.Ref (Option Completions) ← IO.mkRef none
private initialize environments : IO.Ref (Array (String × Environment)) ← IO.mkRef #[]

private def positionJson (p : Position) : Json :=
  Json.mkObj [("line", toJson p.line), ("column", toJson p.column)]

private def rangeJson (fileMap : FileMap) (r : Syntax.Range) : Json :=
  Json.mkObj [("pos", positionJson (fileMap.toPosition r.start)),
    ("endPos", positionJson (fileMap.toPosition r.stop))]

private partial def closedExpr (e : Expr) (constants : NameSet := {})
    (locals : NameSet := {}) : MetaM Bool := do
  let e ← instantiateMVars e
  if e.hasMVar || e.hasSorry then return false
  match e with
  | .fvar id =>
    if locals.contains id.name then return true
    let some d := (← getLCtx).find? id | return false
    let locals := locals.insert id.name
    if !(← closedExpr d.type constants locals) then return false
    match d.value? with
    | some value => closedExpr value constants locals
    | none => return true
  | .const name _ =>
    let env ← getEnv
    if constants.contains name || (env.getModuleIdxFor? name).isSome then return true
    let some info := env.find? name | return false
    let constants := constants.insert name
    if !(← closedExpr info.type constants locals) then return false
    match info.value? (allowOpaque := true) with
    | some value => closedExpr value constants locals
    | none => return true
  | .app f a => return (← closedExpr f constants locals) && (← closedExpr a constants locals)
  | .lam _ type body _ | .forallE _ type body _ =>
    return (← closedExpr type constants locals) && (← closedExpr body constants locals)
  | .letE _ type value body _ =>
    return (← closedExpr type constants locals) && (← closedExpr value constants locals) && (← closedExpr body constants locals)
  | .mdata _ value | .proj _ _ value => closedExpr value constants locals
  | _ => return true

private partial def declarationTokens (stx : Syntax) : Array Syntax.Range := Id.run do
  let mut ranges := #[]
  if stx.isOfKind ``Parser.Command.declaration then
    if let some range := stx[1][0].getRange? then ranges := ranges.push range
  if stx.isOfKind ``Parser.Command.declId then
    if let some range := stx.getRange? then ranges := ranges.push range
  for child in stx.getArgs do ranges := ranges ++ declarationTokens child
  return ranges

private def checkedTerms (tree : Elab.InfoTree) (declarations : Array Syntax.Range) : IO (Array Syntax.Range × Bool) := do
  let terms := tree.foldInfo (init := #[]) fun ctx info entries =>
    match info with
    | .ofTermInfo ti => entries.push (ctx, ti)
    | _ => entries
  let mut ranges := #[]
  let mut complete := true
  for (ctx, ti) in terms do
    if ti.isBinder && !ti.expr.isFVar then continue
    if let some range := ti.stx.getRange? then
      if declarations.any (fun decl => decl.start ≤ range.start && range.stop ≤ decl.stop) then continue
    let good ← try
      ctx.runMetaM ti.lctx do
        return (← closedExpr ti.expr) && (← closedExpr (← Meta.inferType ti.expr))
      catch _ => pure false
    complete := complete && good
    if good then
      if let some range := ti.stx.getRange? (canonicalOnly := true) then
        ranges := ranges.push range
  return (ranges, complete)

private partial def binderRanges (stx : Syntax) : Array Syntax.Range := Id.run do
  let mut ranges := #[]
  if [``Parser.Term.explicitBinder, ``Parser.Term.implicitBinder,
      ``Parser.Term.strictImplicitBinder, ``Parser.Term.instBinder,
      ``Parser.Command.declSig, ``Parser.Command.optDeclSig].contains stx.getKind then
    if let some range := stx.getRange? then ranges := ranges.push range
  for child in stx.getArgs do ranges := ranges ++ binderRanges child
  return ranges

private def messageJson (fileMap : FileMap) (msg : Message) : IO Json := do
  let diagnostic := (← Widget.msgToInteractiveDiagnostic fileMap msg false).toDiagnostic
  return Json.mkObj [
    ("pos", positionJson msg.pos), ("endPos", toJson (msg.endPos.map positionJson)),
    ("severity", Json.str <| match msg.severity with
      | .error => "error" | .warning => "warning" | .information => "information"),
    ("data", diagnostic.message), ("isSilent", toJson msg.isSilent),
    ("kind", toJson msg.kind.toString)]

private def baseEnvironment (header : Elab.HeaderSyntax) : IO Environment := do
  let imports := Elab.headerToImports header
  let isModule := Elab.HeaderSyntax.isModule header
  let key := s!"{repr imports}:{isModule}"
  if let some (_, env) := (← environments.get).find? (·.1 == key) then return env
  unsafe enableInitializersExecution
  let env ← importModules imports {} 0
    (level := if isModule then .server else .private) (loadExts := true) (leakEnv := true)
  environments.modify fun cache => (cache.push (key, env)).extract (cache.size + 1 - min (cache.size + 1) 4) (cache.size + 1)
  return env

private def check (code fileName : String) : IO Json := do
  lastRun.set none
  lastCompletions.set none
  let inputCtx := Parser.mkInputContext code fileName
  let (header, parserState, headerMessages) ← Parser.parseHeader inputCtx
  let env ← baseEnvironment header
  let env := env.setMainModule (Name.mkSimple <| (System.FilePath.mk fileName).fileStem.getD "_stdin")
  let collect : Elab.Frontend.FrontendM (MessageLog × Array CommandInfo × Array Syntax.Range × Array Syntax.Range) := do
    let mut messages := headerMessages
    let mut commands := #[]
    let mut checked := #[]
    let mut binders := #[]
    if !headerMessages.hasErrors then
      if let some range := header.raw.getRange? then checked := checked.push range
    let mut done := false
    while !done do
      Elab.Frontend.updateCmdPos
      let state ← Elab.Frontend.getCommandState
      let scope := state.scopes.head!
      let parserContext := {
        env := state.env
        options := scope.opts
        currNamespace := scope.currNamespace
        openDecls := scope.openDecls }
      let (stx, parserState, parseMessages) :=
        Parser.parseCommand inputCtx parserContext (← Elab.Frontend.getParserState) {}
      modify fun state => { state with commands := state.commands.push stx }
      Elab.Frontend.setParserState parserState
      Elab.Frontend.elabCommandAtFrontend stx
      done := Parser.isTerminalCommand stx
      let state ← Elab.Frontend.getCommandState
      let diagnostics := parseMessages ++ state.messages
      messages := messages ++ diagnostics
      let infoState ← if state.infoState.lazyAssignment.isEmpty then pure state.infoState
        else IO.wait state.infoState.substituteLazy
      binders := binders ++ binderRanges stx
      let mut complete := !stx.hasMissing && !diagnostics.hasErrors &&
        !diagnostics.toList.any (fun m => m.data.hasTag (· == `hasSorry))
      if let some tree := infoState.trees[0]? then
        commands := commands.push { stx, tree }
      for tree in infoState.trees do
        let (terms, closed) ← liftM <| checkedTerms tree (declarationTokens stx)
        checked := checked ++ terms
        complete := complete && closed
      if complete && !done then
        if let some range := stx.getRange? then checked := checked.push range
    return (messages, commands, checked, binders)
  let ((messages, commands, checked, binders), state) ← StateRefT'.run (ReaderT.run collect { inputCtx })
    { commandState := Elab.Command.mkState env headerMessages {}, parserState, cmdPos := parserState.pos }
  lastRun.set (some { fileMap := inputCtx.fileMap, env := state.commandState.env, commands })
  return Json.mkObj [
    ("messages", toJson (← messages.toList.toArray.mapM (messageJson inputCtx.fileMap))),
    ("checked", toJson (checked.map (rangeJson inputCtx.fileMap))),
    ("binders", toJson (binders.map (rangeJson inputCtx.fileMap)))]

private def wasmPosJson (p : Position) : Json :=
  Json.mkObj [("line", p.line), ("column", p.column)]

/-- The command of `run` that `pos` falls in: the last one starting at or
before it. A cursor after the code's last character belongs to its last
command, not to the end of the input, which starts there too. -/
private def wasmCommandAt? (run : Run) (pos : String.Pos.Raw) : Option CommandInfo :=
  run.commands.reverse.find? fun cmd =>
    !cmd.stx.isOfKind ``Parser.Command.eoi && cmd.stx.getPos?.any (· ≤ pos)

private def wasmGoalJson (goal : Widget.InteractiveGoal) : Json :=
  Json.mkObj [
    ("name", toJson goal.userName?),
    ("hyps", Json.arr <| goal.hyps.map fun h => Json.mkObj [
      ("names", toJson h.names),
      ("type", Json.str h.type.stripTags),
      ("value", toJson (h.val?.map (·.stripTags)))]),
    ("target", Json.str goal.type.stripTags)]

/-- The goals of the tactic proof at `pos`, as the language server's
`$/lean/plainGoal` reports them; `null` where there is no tactic. -/
private def wasmGoalsAt (fileMap : FileMap) (tree : Elab.InfoTree) (pos : String.Pos.Raw) :
    IO Json := do
  let results := tree.goalsAt? fileMap pos
  if results.isEmpty then return .null
  let mut goals := #[]
  for { ctxInfo := ci, tacticInfo := ti, useAfter, .. } in results do
    let ci := { ci with mctx := if useAfter then ti.mctxAfter else ti.mctxBefore }
    let gs ← ci.runMetaM {} do
      (if useAfter then ti.goalsAfter else ti.goalsBefore).toArray.mapM Widget.goalToInteractive
    goals := goals ++ gs.map wasmGoalJson
  return .arr goals

/-- The expected type of the term at `pos`, with its context, as the language
server's `$/lean/plainTermGoal` reports it. -/
private def wasmTermGoalAt (tree : Elab.InfoTree) (pos : String.Pos.Raw) : IO Json := do
  let some { ctx := ci, info := i@(.ofTermInfo ti), .. } := tree.termGoalAt? pos
    | return .null
  let ty ← ci.runMetaM i.lctx do
    instantiateMVars <| ti.expectedType?.getD (← Meta.inferType ti.expr)
  -- A binder's own hypothesis is the binder itself.
  let lctx := if ti.isBinder then i.lctx.pop else i.lctx
  let goal ← ci.runMetaM lctx do
    Widget.goalToInteractive (← Meta.mkFreshExprMVar ty).mvarId!
  return wasmGoalJson goal

/-- The hover text at `pos`, chosen as the language server's hover chooses it:
the info tree's, unless the docstring of syntax around `pos` (a tactic's,
say) belongs to a narrower range. -/
private def wasmHoverAt (run : Run) (cmd : CommandInfo) (pos : String.Pos.Raw) :
    IO Json := do
  let hover (text : String) (r : Syntax.Range) : Json := Json.mkObj [
    ("text", Json.str text),
    ("pos", wasmPosJson (run.fileMap.toPosition r.start)),
    ("endPos", wasmPosJson (run.fileMap.toPosition r.stop))]
  let stxDoc? ← match cmd.stx.findStack? (·.getRange?.any (·.contains pos)) with
    | some stack => stack.findSomeM? fun (stx, _) => do
      let .node _ kind _ := stx | pure none
      return (← findDocString? run.env kind).map (·, stx.getRange?.get!)
    | none => pure none
  if let some result := cmd.tree.hoverableInfoAtM? (m := Id) pos then
    if let some range := result.info.range? then
      if stxDoc?.all fun (_, stxRange) => stxRange.includes range then
        if let some fmt ← result.info.fmtHover? result.ctx then
          return hover (toString fmt.fmt) range
  if let some (doc, range) := stxDoc? then
    return hover doc range
  return .null

private def infoAt (line column : UInt32) : IO Json := do
  let mut goals := Json.null
  let mut termGoal := Json.null
  let mut hover := Json.null
  if let some run ← lastRun.get then
    let pos := run.fileMap.ofPosition ⟨line.toNat, column.toNat⟩
    if let some cmd := wasmCommandAt? run pos then
      goals ← wasmGoalsAt run.fileMap cmd.tree pos
      termGoal ← wasmTermGoalAt cmd.tree pos
      hover ← wasmHoverAt run cmd pos
  return (Json.mkObj [("goals", goals), ("termGoal", termGoal), ("hover", hover)])

private def completeAt (line column : UInt32) : IO Json := do
  lastCompletions.set none
  let mut items := #[]
  let mut incomplete := true
  if let some run ← lastRun.get then
    let leanPos : Position := ⟨line.toNat, column.toNat⟩
    let pos := run.fileMap.ofPosition leanPos
    if let some cmd := wasmCommandAt? run pos then
      let find := Server.Completion.find? "file:///input.lean" (run.fileMap.leanPosToLspPos leanPos)
        run.fileMap pos cmd.stx cmd.tree {}
      if let .ok list ← find.run (← Server.RequestCancellationToken.new) then
        lastCompletions.set
          (some { fileMap := run.fileMap, pos, command := cmd, items := list.items })
        incomplete := list.isIncomplete
        items := list.items.map fun item => Json.mkObj <|
          [("label", Json.str item.label),
           ("deprecated", Json.bool (item.tags?.any (·.contains .deprecated)))] ++
          (item.kind?.map fun k => ("kind", toJson k)).toList
  return (Json.mkObj [("items", Json.arr items), ("incomplete", incomplete)])



def rpc (payload : String) : IO Unit := do
  let request ← IO.ofExcept (Json.parse payload)
  let method ← IO.ofExcept (request.getObjValAs? String "method")
  let line := (request.getObjValAs? Nat "line").toOption.getD 0
  let column := (request.getObjValAs? Nat "column").toOption.getD 0
  let answer ← match method with
    | "check" => do
      let source ← IO.ofExcept (request.getObjValAs? String "source")
      let filename ← IO.ofExcept (request.getObjValAs? String "filename")
      check source filename
    | "info" => infoAt line.toUInt32 column.toUInt32
    | "complete" => completeAt line.toUInt32 column.toUInt32
    | _ => throw <| IO.userError "Unknown editor request."
  IO.println (Json.mkObj [("ccgo", answer)]).compress

end CCGo.Editor
