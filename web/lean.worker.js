/* Lean browser bridge, based on cauli/lean4-wasm-in-browser (Apache-2.0).
 * The ABI and snapshot belong to the exact release in lean-runtime.json. */
let runtime, captured, moduleLibrary, catalogEnabled;
let editorModule, editorImports, editorReady;
const version = new URL(self.location.href).searchParams.get("runtime");
const base = new URL(version ? `./lean/${version}/` : "./lean/", self.location.href).href;
const cacheName = "ccgo-lean-runtime-v1";

function mkdir(directory) {
  runtime.FS.mkdirTree(directory);
}

function string(value) {
  const pointer = runtime.stringToNewUTF8(value);
  const result = runtime._lean_mk_string(pointer);
  runtime._free(pointer);
  return result;
}

function call(name, ...args) {
  const result = runtime[name](...args);
  if (runtime.getValue(result + 7, "i8") !== 0) {
    runtime._lean_io_result_show_error(result);
    throw new Error(captured?.filter(text => !text.startsWith("{")).join("\n") || "Lean could not complete this request.");
  }
  return result;
}

async function bytes(url, compressed = false) {
  let cache, response;
  try { cache = await caches.open(cacheName); response = await cache.match(url); }
  catch { /* Lean can run without a persistent asset cache. */ }
  if (!response) {
    response = await fetch(url);
    if (!response.ok) throw new Error(`Cannot load Lean (${response.status}): ${url}`);
    try { await cache?.put(url, response.clone()); } catch { /* Storage is optional. */ }
  }
  return new Uint8Array(await new Response(compressed
    ? response.body.pipeThrough(new DecompressionStream("gzip")) : response.body).arrayBuffer());
}

// The library is a standard tar archive of the pinned .olean and .ir files.
async function library(name = "library") {
  const data = await bytes(base + name + ".tar.gz", true);
  unpack(data);
}

function unpack(data) {
  const decoder = new TextDecoder();
  for (let offset = 0; offset + 512 <= data.length;) {
    const header = data.subarray(offset, offset + 512);
    const text = (start, length) => decoder.decode(header.subarray(start, start + length)).replace(/\0.*$/s, "");
    const name = text(0, 100), prefix = text(345, 155);
    if (!name) break;
    const size = parseInt(text(124, 12).trim() || "0", 8);
    const filename = (prefix ? prefix + "/" : "") + name;
    if (header[156] === 48 || header[156] === 0) {
      const path = "/lib/lean/" + filename.replace(/^\.\//, "");
      mkdir(path.slice(0, path.lastIndexOf("/")));
      runtime.FS.writeFile(path, data.subarray(offset + 512, offset + 512 + size));
    }
    offset += 512 + Math.ceil(size / 512) * 512;
  }
}

function writeFiles(files) {
  for (const file of files) {
    mkdir(file.path.slice(0, file.path.lastIndexOf("/")));
    runtime.FS.writeFile(file.path, file.data);
  }
}

const rawString = text => {
  let hashes = "#";
  while (text.includes('"' + hashes)) hashes += "#";
  return `r${hashes}"${text}"${hashes}`;
};

async function prepareEditor() {
  if (editorReady) return;
  await imports(editorImports);
  if (!runtime.FS.analyzePath("/workspace/" + editorModule + ".olean").exists)
    throw new Error("Lean's semantic editor module is unavailable.");
  captured = [];
  editorReady = true;
}

async function editorRequest(request) {
  await prepareEditor();
  captured = [];
  call("_lean_wasm_compile_with_context", string("import " + editorModule + "\n"),
    string("run_cmd liftM <| " + editorModule + ".rpc " + rawString(JSON.stringify(request))), string("CCGoEditorRPC.lean"));
  // `run_cmd` captures IO output inside its informational diagnostic.
  const lines = [...captured, ...jsonMessages(captured).flatMap(message => message.data.split("\n"))];
  const answer = lines.flatMap(line => {
    try { const json = JSON.parse(line); return Object.hasOwn(json, "ccgo") ? [json.ccgo] : []; }
    catch { return []; }
  }).at(-1);
  if (answer === undefined) throw new Error(jsonMessages(captured).map(message => message.data).join("\n") || "Lean's editor did not return a result.");
  return answer;
}

const jsonMessages = lines => lines.flatMap(line => {
  if (!line.startsWith("{")) return [];
  try { const message = JSON.parse(line); return message.pos && message.severity ? [message] : []; }
  catch { return []; }
});

const standardLibraries = names => catalogEnabled ? [] : names.some(name => /^Lean(?:\.|$)/.test(name)) ? ["Std", "Lean"]
  : names.some(name => /^Std(?:\.|$)/.test(name)) ? ["Std"] : [];

// The regular Lean CLI emits real module artifacts. It owns this short-lived
// worker, keeping CLI shutdown and task management out of the editor instance.
async function compileModule(data) {
  catalogEnabled = (await (await fetch(base + "runtime.json")).json()).moduleCatalog;
  const packs = [await bytes(base + "library.tar.gz", true)];
  const snapshot = await bytes(base + "snapshots/init.snap.gz", true);
  for (const name of standardLibraries(data.imports)) {
    packs.push(await bytes(base + name + ".tar.gz", true));
    libraries.add(name);
  }
  captured = [];
  const output = data.path.slice(0, -5) + ".olean";
  self.Module = {
    arguments: ["--json", "--root=/workspace", "--incr-load=/snapshots/init.snap", "-D", "Elab.async=false", "-o", output, data.path],
    locateFile: name => base + name,
    mainScriptUrlOrBlob: base + "lean.js",
    print: text => captured.push(text),
    printErr: text => { if (!text.startsWith("[DEBUG")) captured.push(text); },
    preRun: [() => {
      runtime = self.Module;
      runtime.ENV.LEAN_PATH = "/workspace:/lib/lean";
      mkdir("/lib/lean"); mkdir("/bin"); mkdir("/workspace");
      runtime.FS.chdir("/workspace");
      for (const pack of packs) unpack(pack);
      mkdir("/snapshots");
      runtime.FS.writeFile("/snapshots/init.snap", snapshot);
      runtime.FS.writeFile("/snapshots/init.snap.deps", "[]");
      writeFiles([...(data.files ?? []), { path: data.path, data: data.code }]);
      self.addRunDependency("ccgo-library");
      imports(data.imports).then(() => self.removeRunDependency("ccgo-library"), error => postMessage({ id: data.id, error: error.message }));
    }],
    onAbort: reason => postMessage({ id: data.id, error: String(reason) }),
    onExit: status => {
      const files = [];
      for (const suffix of [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"]) {
        const path = data.path.slice(0, -5) + suffix;
        if (runtime.FS.analyzePath(path).exists) files.push({ path, data: runtime.FS.readFile(path) });
      }
      postMessage({ id: data.id, value: { status, files, messages: jsonMessages(captured) } });
    },
  };
  importScripts(base + "lean.js");
}

const libraries = new Set();
async function imports(names = []) {
  for (const name of standardLibraries(names)) {
    if (libraries.has(name)) continue;
    postMessage({ type: "progress", message: `Loading Lean's ${name} library…` });
    await library(name);
    libraries.add(name);
  }
  const external = names.filter(name => !/^Init(?:\.|$)/.test(name) && (catalogEnabled || !/^(?:Std|Lean)(?:\.|$)/.test(name)) && !runtime.FS.analyzePath("/workspace/" + name.replaceAll(".", "/") + ".olean").exists);
  if (!external.length) return;
  if (!moduleLibrary) {
    const { LeanLibrary } = await import("./lean-library.mjs");
    const config = await (await fetch(base + "runtime.json")).json();
    moduleLibrary = new LeanLibrary({ base: base + "modules/", leanCommit: config.leanCommit, mathlibCommit: config.mathlibCommit, fetchBytes: bytes,
      available: name => runtime.FS.analyzePath("/lib/lean/" + name.replaceAll(".", "/") + ".olean").exists,
      writeFile: (name, data) => writeFiles([{ path: "/lib/lean/" + name, data }]),
      progress: message => postMessage({ type: "progress", message }),
      discard: async url => { try { await (await caches.open(cacheName)).delete(url); } catch { /* Storage is optional. */ } },
    });
  }
  await moduleLibrary.load(external);
}

async function start() {
  const config = await (await fetch(base + "runtime.json")).json();
  catalogEnabled = config.moduleCatalog;
  postMessage({ type: "progress", message: "Loading Lean 4…" });
  await new Promise((resolve, reject) => {
    self.Module = {
      noInitialRun: true,
      locateFile: name => base + name,
      mainScriptUrlOrBlob: base + "lean.js",
      print: text => captured?.push(text),
      printErr: text => {
        if (!/^\s*\[(?:DEBUG|WASM|PROFILE|PWORKER|COMPILE)/.test(text)) {
          captured?.push(text);
          postMessage({ type: "activity" });
        }
      },
      onAbort: reason => reject(new Error(String(reason))),
      preRun: [() => {
        runtime = self.Module;
        runtime.ENV.LEAN_PATH = "/workspace:/lib/lean";
        mkdir("/lib/lean");
        mkdir("/bin");
        mkdir("/workspace");
        runtime.FS.chdir("/workspace");
      }],
      onRuntimeInitialized: () => {
        try {
          runtime._lean_initialize_runtime_module();
          runtime._lean_initialize();
          runtime._lean_io_mark_end_initialization();
          runtime._lean_init_task_manager?.();
          runtime._lean_enable_initializer_execution?.();
          call("_lean_init_search_path");
          self._emscripten_runtime_keepalive_push();
          resolve();
        } catch (error) { reject(error); }
      },
    };
    importScripts(base + "lean.js");
  });
  postMessage({ type: "progress", message: "Preparing Lean's library…" });
  await library();
  mkdir("/snapshots");
  runtime.FS.writeFile("/snapshots/init.snap", await bytes(base + "snapshots/init.snap.gz", true));
  runtime.FS.writeFile("/snapshots/init.snap.deps", "[]");
  const result = call("_lean_wasm_load_snapshot", string("/snapshots/init.snap"));
  const box = runtime.getValue(result + 8, "i32");
  if (runtime.getValue(box + 8, "i32") !== 0) throw new Error("Lean's initial environment could not be loaded.");
  runtime.FS.unlink("/snapshots/init.snap");
  postMessage({ type: "ready", version: config.version });
}

self.onmessage = async ({ data }) => {
  try {
    if (data.method === "module") { await compileModule(data); return; }
    if (data.method === "start") { await start(); return; }
    captured = [];
    let value;
    if (data.method === "check") {
      const start = performance.now();
      try {
        await imports(data.imports);
        value = await editorRequest({ method: "check", source: data.code, filename: data.path });
      }
      catch (error) {
        if (error instanceof WebAssembly.RuntimeError) throw error;
        captured.push(JSON.stringify({ severity: "error", data: error.message, kind: "import", pos: data.importPosition ?? { line: 1, column: 0 } }));
      }
      value = { ...value, messages: value?.messages ?? jsonMessages(captured), millis: performance.now() - start };
    } else if (data.method === "files") {
      writeFiles(data.files);
      if (data.editorModule) editorModule = data.editorModule;
      if (data.editorImports) editorImports = data.editorImports;
      value = true;
    } else if (data.method === "_lean_wasm_info_at" || data.method === "_lean_wasm_complete") {
      value = await editorRequest({ method: data.method === "_lean_wasm_info_at" ? "info" : "complete", line: data.args[0], column: data.args[1] });
    } else {
      call(data.method, ...(data.args ?? []));
      value = captured.flatMap(line => {
        if (!line.startsWith("{")) return [];
        try { return [JSON.parse(line)]; } catch { return []; }
      }).at(-1) ?? null;
    }
    postMessage({ id: data.id, value });
  } catch (error) {
    const fatal = data.method === "start" || error instanceof WebAssembly.RuntimeError;
    const message = /out of memory|allocation failed/i.test(error.message)
      ? "Lean reached the browser's memory limit. Your files are retained. Try narrower imports instead of importing all of Mathlib."
      : error.message;
    postMessage({ id: data.id, type: fatal ? "fatal" : undefined, error: message });
  } finally { if (data.method !== "module") captured = null; }
};
