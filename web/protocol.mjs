export function editorRange(range) {
  return {
    startLineNumber: range.start.line + 1,
    startColumn: range.start.character + 1,
    endLineNumber: range.end.line + 1,
    endColumn: range.end.character + 1,
  };
}

export function protocolPosition(position) {
  return { line: position.lineNumber - 1, character: position.column - 1 };
}

// Only the newest document revision may update the editor or its inspector.
export class RevisionQueue {
  constructor(send) {
    this.send = send;
    this.opened = false;
    this.busy = false;
    this.sent = -1;
    this.checked = -1;
    this.latest = null;
  }

  update(version, text) {
    this.latest = { version, text };
  }

  flush() {
    if (!this.latest || this.busy || this.latest.version === this.sent)
      return false;
    const latest = this.latest;
    this.busy = true;
    this.sent = latest.version;
    this.send(
      this.opened ? "textDocument/didChange" : "textDocument/didOpen",
      latest,
    );
    this.opened = true;
    return true;
  }

  complete(version) {
    this.busy = false;
    this.checked = version;
    const current = version === this.latest?.version;
    this.flush();
    return current;
  }
}
