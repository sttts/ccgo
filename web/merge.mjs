const maxCells = 1_000_000;
const lines = (text) => text.match(/[^\n]*\n|[^\n]+$/g) ?? [];

// Keep original line endings and trim common edges before allocating the LCS table.
function changes(base, value) {
  let first = 0;
  while (first < base.length && first < value.length && base[first] === value[first]) first++;
  let end = base.length, last = value.length;
  while (end > first && last > first && base[end - 1] === value[last - 1]) { end--; last--; }
  const n = end - first, m = last - first, width = m + 1;
  if ((n + 1) * width > maxCells) return null;
  const table = new Uint32Array((n + 1) * width);
  for (let i = n - 1; i >= 0; i--)
    for (let j = m - 1; j >= 0; j--)
      table[i * width + j] = base[first + i] === value[first + j]
        ? 1 + table[(i + 1) * width + j + 1]
        : Math.max(table[(i + 1) * width + j], table[i * width + j + 1]);
  const result = [];
  let i = 0, j = 0, hunk = null;
  const flush = () => {
    if (hunk?.lines.length > 1 && hunk.lines.length === hunk.end - hunk.start)
      for (let offset = 0; offset < hunk.lines.length; offset++)
        result.push({ start: hunk.start + offset, end: hunk.start + offset + 1, lines: [hunk.lines[offset]] });
    else if (hunk) result.push(hunk);
    hunk = null;
  };
  while (i < n || j < m) {
    if (i < n && j < m && base[first + i] === value[first + j]) {
      flush(); i++; j++;
      continue;
    }
    hunk ??= { start: first + i, end: first + i, lines: [] };
    if (j < m && (i === n || table[i * width + j + 1] >= table[(i + 1) * width + j]))
      hunk.lines.push(value[first + j++]);
    else hunk.end = first + ++i;
  }
  flush();
  return result;
}

function overlaps(a, b) {
  if (a.start === a.end && b.start === b.end) return a.start === b.start;
  if (a.start === a.end) return b.start < a.start && a.start < b.end;
  if (b.start === b.end) return a.start < b.start && b.start < a.end;
  return a.start < b.end && b.start < a.end;
}

function apply(base, start, end, edits) {
  const output = [];
  let cursor = start;
  for (const edit of edits) {
    output.push(base.slice(cursor, edit.start).join(""), edit.lines.join(""));
    cursor = edit.end;
  }
  output.push(base.slice(cursor, end).join(""));
  return output.join("");
}

function conflict(base, local, original, eol) {
  const section = (marker, text) => marker + eol + text + (text && !text.endsWith("\n") ? eol : "");
  return section("<<<<<<< Your version", local) +
    section("||||||| Previous original", base) +
    section("=======", original) + ">>>>>>> Current original" + eol;
}

// Only overlapping, different edits conflict. No side of a conflict is discarded.
export function mergeText(baseText, localText, originalText) {
  if (localText === baseText) return { text: originalText, conflicts: 0 };
  if (originalText === baseText || localText === originalText) return { text: localText, conflicts: 0 };
  const base = lines(baseText), eol = localText.includes("\r\n") ? "\r\n" : "\n";
  const local = changes(base, lines(localText)), original = changes(base, lines(originalText));
  if (!local || !original)
    return { text: conflict(baseText, localText, originalText, eol), conflicts: 1, limited: true };
  const edits = [...local.map(edit => ({ ...edit, side: "local" })), ...original.map(edit => ({ ...edit, side: "original" }))]
    .sort((a, b) => a.start - b.start || a.end - b.end);
  const output = [];
  let cursor = 0, conflicts = 0;
  for (let i = 0; i < edits.length;) {
    const group = [edits[i++]];
    while (i < edits.length && group.some(edit => overlaps(edit, edits[i]))) group.push(edits[i++]);
    const start = group[0].start, end = Math.max(...group.map(edit => edit.end));
    const old = base.slice(start, end).join("");
    const ours = apply(base, start, end, group.filter(edit => edit.side === "local"));
    const incoming = apply(base, start, end, group.filter(edit => edit.side === "original"));
    output.push(base.slice(cursor, start).join(""));
    if (ours === incoming || incoming === old) output.push(ours);
    else if (ours === old) output.push(incoming);
    else { output.push(conflict(old, ours, incoming, eol)); conflicts++; }
    cursor = end;
  }
  output.push(base.slice(cursor).join(""));
  return { text: output.join(""), conflicts };
}

export function conflictCount(text) {
  return (text.match(/^<<<<<<< Your version\r?$/gm) ?? []).length;
}
