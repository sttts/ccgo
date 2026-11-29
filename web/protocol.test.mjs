import assert from "node:assert/strict";
import test from "node:test";
import { RevisionQueue, editorRange, protocolPosition } from "./protocol.mjs";

test("positions use LSP's zero-based UTF-16 columns without byte conversion in JS", () => {
  assert.deepEqual(
    editorRange({
      start: { line: 1, character: 3 },
      end: { line: 2, character: 7 },
    }),
    { startLineNumber: 2, startColumn: 4, endLineNumber: 3, endColumn: 8 },
  );
  assert.deepEqual(protocolPosition({ lineNumber: 2, column: 4 }), {
    line: 1,
    character: 3,
  });
});

test("rapid revisions coalesce and a stale result never becomes current", () => {
  const sent = [];
  const queue = new RevisionQueue((method, document) =>
    sent.push({ method, ...document }),
  );
  queue.update(1, "first");
  queue.flush();
  queue.update(2, "second");
  queue.update(3, "newest");
  assert.equal(queue.flush(), false);
  assert.equal(queue.complete(1), false);
  assert.deepEqual(
    sent.map((value) => value.version),
    [1, 3],
  );
  assert.equal(sent[1].method, "textDocument/didChange");
  assert.equal(queue.complete(3), true);
  assert.equal(queue.checked, 3);
  assert.equal(queue.flush(), false);
});
