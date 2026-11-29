import "./generated/wasm_exec.js";
import wasmURL from "./generated/ccgo.wasm?url";

const queued = [];
let ready = false;

function handle(message) {
  try {
    for (const response of JSON.parse(
      globalThis.ccgoHandle(JSON.stringify(message)),
    )) {
      self.postMessage(response);
    }
  } catch (error) {
    self.postMessage({ type: "fatal", message: error.message });
  }
  self.postMessage({ type: "idle" });
}

self.onmessage = ({ data }) => {
  if (ready) handle(data);
  else queued.push(data);
};

async function start() {
  const go = new globalThis.Go();
  const response = await fetch(wasmURL);
  if (!response.ok)
    throw new Error(`Cannot load the language service (${response.status}).`);
  const { instance } = await WebAssembly.instantiate(
    await response.arrayBuffer(),
    go.importObject,
  );
  go.run(instance).catch((error) =>
    self.postMessage({ type: "fatal", message: error.message }),
  );
  if (typeof globalThis.ccgoHandle !== "function")
    throw new Error("Language service did not start.");
  ready = true;
  self.postMessage({ type: "ready" });
  for (const message of queued.splice(0)) handle(message);
}

start().catch((error) =>
  self.postMessage({ type: "fatal", message: error.message }),
);
