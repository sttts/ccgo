import runtimePin from "./lean-runtime.json";
import { leanAssetVersion } from "./lean-library.mjs";
import editorSource from "./lean-check.lean?raw";
import { leanCheckedRegions, leanDependencies, leanDependencyImport, leanImportEntries, leanImports, leanHoles, leanPosition, leanRange } from "./languages.mjs";

const runtime = { ...runtimePin, version: leanAssetVersion(runtimePin.version, typeof __CCGO_LEAN_LIBRARY_ID__ === "undefined" ? null : __CCGO_LEAN_LIBRARY_ID__) };

const cancelled = () => Object.assign(new Error("Obsolete Lean request."), { code: -32800 });
let engine;

function leanWorker() {
  const url = new URL("./lean.worker.js", document.baseURI);
  url.searchParams.set("runtime", runtime.version);
  return new Worker(url);
}

class LeanEngine {
  constructor(progress) {
    this.pending = new Map();
    this.nextID = 0;
    this.tail = Promise.resolve();
    this.progress = progress;
    this.moduleCache = new Map();
    this.boot();
  }

  boot() {
    this.worker?.terminate();
    this.current = null;
    this.worker = leanWorker();
    this.ready = new Promise((resolve, reject) => {
      this.resolveReady = resolve;
      this.rejectReady = reject;
    });
    this.worker.onmessage = ({ data }) => {
      if (data.type === "progress") this.progress(data.message);
      else if (data.type === "ready") this.prepareEditor().then(this.resolveReady, error => this.fail(error));
      else if (data.type === "fatal") this.fail(new Error(data.error));
      else if (data.id) {
        const request = this.pending.get(data.id);
        if (!request) return;
        this.pending.delete(data.id);
        clearTimeout(request.timer);
        if (data.error) request.reject(new Error(data.error));
        else request.resolve(data.value);
      }
    };
    this.worker.onerror = event => this.fail(new Error(event.message || "Lean stopped."));
    this.worker.postMessage({ method: "start" });
    this.startupTimer = setTimeout(() => this.fail(new Error("Lean could not start within three minutes. Your files are retained; retry to restart Lean.")), 180000);
    this.ready.then(() => clearTimeout(this.startupTimer), () => clearTimeout(this.startupTimer));
  }

  fail(error) {
    this.worker.terminate();
    this.rejectReady(error);
    for (const request of this.pending.values()) {
      clearTimeout(request.timer);
      request.reject(error);
    }
    this.pending.clear();
    if (engine === this) engine = null;
  }

  async prepareEditor() {
    if (!this.editorArtifacts) {
      const digest = async data => [...new Uint8Array(await crypto.subtle.digest("SHA-256", data))].map(byte => byte.toString(16).padStart(2, "0")).join("");
      const sourceHash = await digest(new TextEncoder().encode(editorSource));
      this.editorModule = "_CCGoEditor_" + sourceHash;
      const key = new URL(`./lean/${runtime.version}/editor.json?source=${sourceHash}`, document.baseURI).href;
      const matches = artifact => artifact?.sourceHash === sourceHash && artifact?.leanCommit === runtime.leanCommit && artifact?.module === this.editorModule;
      let cache, artifact;
      try {
        cache = await caches.open("ccgo-lean-editor-v1");
        const saved = await cache.match(key);
        if (saved) artifact = await saved.json();
      } catch { /* Persistent storage is optional. */ }
      if (!matches(artifact)) {
        try { await cache?.delete(key); } catch { /* Persistent storage is optional. */ }
        const response = await fetch(key);
        if (!response.ok) throw new Error("Lean editor support is missing from this build. See README.md for the matching lean-editor CI artifact.");
        artifact = await response.json();
      }
      if (!matches(artifact)) throw new Error("Lean editor support is outdated. Rebuild with the matching lean-editor CI artifact.");
      const files = [];
      for (const file of artifact.files) {
        const data = Uint8Array.from(atob(file.data), character => character.charCodeAt(0));
        const allowed = [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"].some(suffix => file.path === "/workspace/" + this.editorModule + suffix);
        if (!allowed || await digest(data) !== file.sha256) {
          await cache?.delete(key);
          throw new Error("Lean's editor module is damaged. Retry to download it again.");
        }
        files.push({ path: file.path, data });
      }
      if (!files.some(file => file.path.endsWith(".olean"))) throw new Error("Lean's editor module is missing.");
      this.editorArtifacts = files;
      try { await cache?.put(key, new Response(JSON.stringify(artifact))); }
      catch { /* The editor works without a persistent cache. */ }
    }
    await this.send("files", { files: this.editorArtifacts, editorModule: this.editorModule, editorImports: leanImports(editorSource) });
  }

  send(method, params = {}) {
    return new Promise((resolve, reject) => {
      const id = ++this.nextID;
      const timer = setTimeout(() => this.fail(new Error("Lean's time limit was reached. Your files are retained; restart the service.")), method === "check" ? 300000 : 60000);
      this.pending.set(id, { resolve, reject, timer });
      this.worker.postMessage({ id, method, ...params });
    });
  }

  run(action) {
    const result = this.tail.then(async () => { await this.ready; return action(); });
    this.tail = result.catch(() => {});
    return result;
  }

  compile(module, files, imports) {
    const worker = leanWorker();
    return new Promise((resolve, reject) => {
      const finish = (error, value) => {
        clearTimeout(timer);
        worker.terminate();
        if (error) reject(error); else resolve(value);
      };
      const timer = setTimeout(() => finish(new Error(`Lean took too long to build ${module.filename}.`)), 180000);
      worker.onerror = event => finish(new Error(event.message || "Lean's module compiler stopped."));
      worker.onmessage = ({ data }) => {
        if (data.type === "progress") { this.progress(data.message); return; }
        if (data.id !== 1) return;
        finish(data.error ? new Error(data.error) : null, data.value);
      };
      this.progress(`Building Lean module ${module.filename}…`);
      worker.postMessage({ id: 1, method: "module", path: "/workspace/" + module.filename, code: module.source, files, imports });
    });
  }

  async dependencies(modules, rootUri) {
    const fingerprint = JSON.stringify([rootUri, modules]);
    if (this.dependencyFingerprint === fingerprint) return this.dependencyResult;
    const files = [], diagnostics = [];
    let failed = false, incomplete = 0;
    const imports = modules.flatMap(module => leanImports(module.source));
    for (let i = 0; i < modules.length; i++) {
      const module = modules[i], key = JSON.stringify(modules.slice(0, i + 1));
      let compiled = this.moduleCache.get(key);
      if (!compiled) {
        compiled = await this.compile(module, files, imports);
        this.moduleCache.set(key, compiled);
        if (this.moduleCache.size > 32) this.moduleCache.delete(this.moduleCache.keys().next().value);
      }
      files.push(...compiled.files);
      if (!compiled.files.some(file => file.path.endsWith(".olean"))) compiled = { ...compiled, status: compiled.status || 1 };
      const unfinished = compiled.messages.filter(message => message.severity === "error" || message.severity === "warning" && /sorry/.test(message.data ?? message.message));
      if (compiled.status || unfinished.length) {
        const hole = leanHoles(module.source)[0];
        const message = unfinished[0];
        const range = message ? leanRange(module.source, message.pos, message.endPos) : { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } };
        failed ||= !!compiled.status;
        incomplete += compiled.status ? 0 : 1;
        diagnostics.push({ filename: module.filename, failed: !!compiled.status, uri: new URL(module.filename, rootUri).href,
          range: hole ?? range, message: message?.data ?? message?.message ?? "Lean could not build this dependency.", hole: !!hole });
      }
      if (compiled.status) break;
    }

    // Imported environments cache declarations by module name. A changed project
    // or dependency starts a fresh instance so an older module cannot leak in.
    if (this.dependencyFingerprint !== undefined) { this.boot(); await this.ready; }
    if (files.length) await this.send("files", { files });
    this.dependencyFingerprint = fingerprint;
    this.dependencyResult = { diagnostics, failed, incomplete };
    return this.dependencyResult;
  }
}

// Isolation is installed only when Lean is first used; save before its one reload.
export async function ensureLeanIsolation(save, current) {
  if (crossOriginIsolated) return true;
  if (!navigator.serviceWorker) throw new Error("Lean needs service-worker support on HTTPS (or localhost). Your file remains editable.");
  const key = "ccgo.lean-isolation:" + new URL("./", document.baseURI).pathname;
  if (sessionStorage.getItem(key)) {
    sessionStorage.removeItem(key);
    throw new Error("Lean's browser isolation could not be enabled. Check this browser's service-worker settings and retry.");
  }
  await navigator.serviceWorker.register(new URL("./lean-isolation.js", document.baseURI));
  await navigator.serviceWorker.ready;
  if (!navigator.serviceWorker.controller)
    await new Promise(resolve => navigator.serviceWorker.addEventListener("controllerchange", resolve, { once: true }));
  if (!current()) return false;
  if (!save()) throw new Error("Save or download your files before enabling Lean: browser storage is full or unavailable.");
  sessionStorage.setItem(key, "1");
  location.reload();
  return false;
}

// Adapt Lean's own results to the existing inspector and revision protocol.
export class LeanClient {
  constructor(notify, fatal, progress) {
    this.onNotification = notify;
    this.onFatal = fatal;
    this.progress = progress;
    this.disposed = false;
  }

  async start() {
    engine ??= new LeanEngine(this.progress);
    this.engine = engine;
    engine.progress = this.progress;
    await engine.ready;
  }

  dispose() { this.disposed = true; }

  notify(method, params) {
    if (!method.startsWith("textDocument/did")) return;
    this.document = {
      uri: params.textDocument.uri, version: params.textDocument.version,
      source: params.textDocument.text ?? params.contentChanges[0].text,
    };
    this.engine.run(async () => {
      this.assertCurrent();
      const doc = this.document;
      this.checked = await this.check(doc);
      if (!this.disposed)
        this.onNotification("textDocument/publishDiagnostics", { uri: doc.uri, version: doc.version, diagnostics: this.checked.diagnostics });
    }).catch(error => { if (!this.disposed && error.code !== -32800) this.onFatal(error); });
  }

  assertCurrent(params) {
    if (this.disposed || (params && params.version !== this.document.version)) throw cancelled();
  }

  async check(doc) {
    const files = this.workspace?.files ?? {}, rootUri = this.workspace?.rootUri ?? new URL("./", doc.uri).href;
    const filename = decodeURI(doc.uri.slice(rootUri.length));
    let modules, dependencyError;
    try { modules = leanDependencies(files, doc.source, filename); }
    catch (error) { modules = []; dependencyError = error.message; }
    const key = JSON.stringify([doc.uri, doc.source, modules, rootUri]);
    if (this.engine.current === key && this.checked?.version === doc.version) return this.checked;
    const dependencies = await this.engine.dependencies(modules, rootUri);
    this.assertCurrent();
    if (this.engine.current !== key) {
      this.engine.result = dependencies.failed || dependencyError ? { messages: [], millis: 0 }
        : await this.engine.send("check", { code: doc.source, path: "/workspace/" + filename, imports: [...leanImports(doc.source), ...modules.flatMap(module => leanImports(module.source))],
          importPosition: leanPosition(doc.source, leanImportEntries(doc.source)[0]?.range.start ?? { line: 0, character: 0 }),
        });
      this.engine.current = key;
    }
    const result = this.engine.result;
    const messages = result.messages;
    const isOutput = message => message.severity === "information" && /^\s*#(?:eval|check|reduce|print)\b/.test(doc.source.split("\n")[message.pos.line - 1] ?? "");
    const diagnostics = messages.filter(message => !message.isSilent && !isOutput(message)).map(message => ({
      range: leanRange(doc.source, message.pos, message.endPos),
      message: message.data,
      severity: { error: 1, warning: 2, information: 3 }[message.severity],
      code: /^unsolved goals\b/.test(message.data) ? "hole" : "lean",
    }));
    for (const dependency of dependencies.diagnostics) {
      const range = leanDependencyImport(doc.source, files, filename, dependency.filename)?.range
        ?? { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } };
      diagnostics.push({ range, severity: dependency.failed ? 1 : 2, code: dependency.failed ? "lean-import" : "incomplete-import",
        message: dependency.failed ? `Cannot check this import: ${dependency.filename} has errors.` : `${dependency.filename} contains an unfinished Lean proof. Open it to complete the dependency.`,
        relatedInformation: [{ code: dependency.hole ? "hole" : "lean", message: dependency.message, location: { uri: dependency.uri, range: dependency.range } }] });
    }
    if (dependencyError) diagnostics.push({ range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } }, severity: 1, code: "lean-import", message: dependencyError });
    const holes = [];
    const parseError = dependencies.failed || !!dependencyError || messages.some(message => message.severity === "error" && (message.kind === "import" || /^unexpected\b/.test(message.data)));
    if (!parseError) for (const range of leanHoles(doc.source)) {
      const info = await this.infoAt(doc, range.start);
      const goal = info?.termGoal ?? info?.goals?.[0];
      holes.push({ range, expected: goal?.target ?? "Unfinished Lean proof" });
      diagnostics.push({ range, message: `Open Lean goal${goal ? ": " + goal.target : ""}. Replace this placeholder with a proof.`, severity: 4, code: "hole" });
    }
    for (const diagnostic of diagnostics)
      if (/^unsolved goals\b/.test(diagnostic.message) && !holes.some(h => h.range.start.line === diagnostic.range.start.line))
        holes.push({ range: diagnostic.range, expected: diagnostic.message.replace(/^unsolved goals\s*/, "") });
    const errors = diagnostics.filter(d => d.severity === 1 && d.code !== "hole").length;
    const warnings = diagnostics.filter(d => d.severity === 2).length;
    const outputs = messages.filter(m => !m.isSilent && isOutput(m)).map(m => ({
      command: "lean", range: leanRange(doc.source, m.pos, m.endPos),
      values: [{ value: m.data, type: "" }],
    }));
    const ranges = entries => (entries ?? []).filter(entry => entry.endPos &&
      (entry.pos.line < entry.endPos.line || entry.pos.column < entry.endPos.column)).map(entry => leanRange(doc.source, entry.pos, entry.endPos));
    const coverage = leanCheckedRegions(doc.source, dependencies.incomplete ? [] : ranges(result.checked),
      ranges(result.binders), holes.map(hole => hole.range), diagnostics.filter(d => d.severity === 1).map(d => d.range));
    const checkedRanges = coverage.ranges, checkedLines = coverage.lines;
    return { diagnostics, goals: holes, errors, warnings, outputs, checkedRanges, checkedLines, parseError, checkMillis: result.millis, version: doc.version, pendingImports: dependencies.incomplete };
  }

  infoAt(doc, position) {
    const pos = leanPosition(doc.source, position);
    return this.engine.send("_lean_wasm_info_at", { args: [pos.line, pos.column] });
  }

  request(method, params, token) {
    if (method === "ccgo/setWorkspace") { this.workspace = params; return Promise.resolve({ files: Object.keys(params.files).filter(name => name.endsWith(".lean")) }); }
    return this.engine.run(async () => {
      this.assertCurrent(params);
      if (token?.isCancellationRequested) throw cancelled();
      const doc = this.document;
      const checked = await this.check(doc);
      const hole = checked.goals.find(({ range }) => range.start.line === params.position.line && range.start.character <= params.position.character && range.end.character >= params.position.character);
      const info = checked.parseError ? null : await this.infoAt(doc, hole?.range.start ?? params.position);
      if (method === "textDocument/hover") return info?.hover ? { range: leanRange(doc.source, info.hover.pos, info.hover.endPos), contents: { kind: "markdown", value: info.hover.text } } : null;
      if (method === "textDocument/completion") {
        if (checked.parseError) return [];
        const pos = leanPosition(doc.source, params.position);
        const answer = await this.engine.send("_lean_wasm_complete", { args: [pos.line, pos.column] });
        const line = doc.source.split("\n")[params.position.line];
        const word = /[\p{L}\p{N}_']*$/u.exec(line.slice(0, params.position.character))[0];
        const range = { start: { ...params.position, character: params.position.character - word.length }, end: params.position };
        return (answer?.items ?? []).map(item => ({ ...item, textEdit: { range, newText: item.label } }));
      }
      if (method === "textDocument/definition") {
        const entry = leanImportEntries(doc.source).find(({ range }) => range.start.line === params.position.line && range.start.character <= params.position.character && range.end.character >= params.position.character);
        const filename = entry?.name.replaceAll(".", "/") + ".lean";
        return Object.hasOwn(this.workspace?.files ?? {}, filename) ? [{ uri: new URL(filename, this.workspace.rootUri).href, range: { start: { line: 0, character: 0 }, end: { line: 0, character: 0 } } }] : [];
      }
      if (method !== "ccgo/inspect") return [];
      const activeGoal = info?.termGoal ?? info?.goals?.[0];
      const bindings = (activeGoal?.hyps ?? []).flatMap(hyp => hyp.names.map(name => ({ name, type: hyp.type, value: hyp.value, local: true, status: "checked", uri: doc.uri, range: { start: params.position, end: params.position } })));
      const range = hole?.range ?? (info?.hover ? leanRange(doc.source, info.hover.pos, info.hover.endPos) : { start: params.position, end: params.position });
      this.assertCurrent(params);
      return {
        ...checked, uri: doc.uri, version: doc.version, language: "lean",
        status: checked.errors ? "error" : checked.goals.length || checked.warnings || checked.pendingImports ? "incomplete" : "checked",
        evaluable: false, evaluationTargets: [],
        selection: activeGoal ? { range, type: activeGoal.target, status: hole ? "Open goal" : "Lean 4", goal: !!hole } : null,
        contextGroups: [{ id: "local", kind: "local", label: "Local", bindings, files: [], message: checked.parseError ? "Fix the syntax error to inspect this revision." : "Place the cursor on a Lean term or tactic to see its local hypotheses." }],
        proofState: info?.goals ? { phase: "cursor", goals: info.goals.map(goal => ({ label: goal.name, expected: goal.target, context: goal.hyps.flatMap(h => h.names.map(name => ({ name, type: h.type, local: true }))) })) } : null,
      };
    });
  }
}
