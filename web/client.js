import LanguageWorker from "./worker.js?worker";

export class LanguageClient {
  constructor(onNotification, onFatal) {
    this.worker = new LanguageWorker();
    this.pending = new Map();
    this.nextID = 0;
    this.disposed = false;
    this.ready = new Promise((resolve, reject) => {
      this.resolveReady = resolve;
      this.rejectReady = reject;
    });
    this.onFatal = onFatal;
    this.worker.onmessage = ({ data }) => {
      if (data.type === "ready") return this.resolveReady();
      if (data.type === "fatal") return this.fail(new Error(data.message));
      if (data.id !== undefined) {
        const pending = this.pending.get(data.id);
        if (!pending) return;
        this.pending.delete(data.id);
        pending.cancel?.dispose();
        if (data.error)
          pending.reject(
            Object.assign(new Error(data.error.message), {
              code: data.error.code,
            }),
          );
        else pending.resolve(data.result);
      } else {
        onNotification(data.method, data.params);
      }
    };
    this.worker.onerror = (event) => {
      event.preventDefault();
      this.fail(new Error(event.message || "Language worker stopped."));
    };
  }

  async start() {
    await this.ready;
    await this.request("initialize", {
      processId: null,
      rootUri: null,
      capabilities: { general: { positionEncodings: ["utf-16"] } },
    });
    this.notify("initialized", {});
  }

  notify(method, params) {
    if (!this.disposed)
      this.worker.postMessage({ jsonrpc: "2.0", method, params });
  }

  request(method, params, token) {
    if (this.disposed)
      return Promise.reject(new Error("Language service is unavailable."));
    const id = ++this.nextID;
    return new Promise((resolve, reject) => {
      const entry = { resolve, reject };
      this.pending.set(id, entry);
      if (token) {
        entry.cancel = token.onCancellationRequested(() => {
          this.pending.delete(id);
          this.notify("$/cancelRequest", { id });
          reject(
            Object.assign(new Error("Request cancelled"), { code: -32800 }),
          );
        });
      }
      this.worker.postMessage({ jsonrpc: "2.0", id, method, params });
    });
  }

  fail(error) {
    if (this.disposed) return;
    this.rejectReady(error);
    this.dispose();
    this.onFatal(error);
  }

  dispose() {
    this.disposed = true;
    this.worker.terminate();
    for (const pending of this.pending.values()) {
      pending.cancel?.dispose();
      pending.reject(
        Object.assign(new Error("Language service restarted."), {
          code: -32800,
        }),
      );
    }
    this.pending.clear();
  }
}
