export function sourceLanguage(filename = "") {
  if (leanConfiguration(filename)) return "plaintext";
  if (filename.endsWith(".lean")) return "lean";
  if (filename.endsWith(".mod")) return "ccgo-module";
  return "ccgo";
}

export const leanConfiguration = name => ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"].includes(name.split("/").at(-1));

// Lean reports code points; Monaco and the existing IDE protocol use UTF-16.
export function leanPosition(source, position) {
  const line = source.split("\n")[position.line] ?? "";
  return { line: position.line + 1, column: Array.from(line.slice(0, position.character)).length };
}

export function leanRange(source, start, end = start) {
  const lines = source.split("\n");
  const position = value => {
    const line = Math.max(0, Math.min(lines.length - 1, (value?.line ?? 1) - 1));
    return { line, character: Array.from(lines[line]).slice(0, value?.column ?? 0).join("").length };
  };
  const first = position(start), last = position(end ?? start);
  if (first.line === last.line && first.character === last.character)
    last.character = Math.min(lines[first.line].length, last.character + 1);
  return { start: first, end: last };
}

// One lexical pass supplies imports, holes and independently checked trivia.
function leanLex(source) {
  const result = source.split("");
  const trivia = [], comments = [];
  let closed = true;
  const blank = (start, end) => { for (let i = start; i < end; i++) if (result[i] !== "\n") result[i] = " "; };
  for (let i = 0; i < source.length;) {
    const start = i;
    const character = source[i] === "'" && !/[\p{L}\p{N}_']/u.test(source[i - 1] ?? "") ? /^'(?:\\(?:u\{[0-9a-fA-F]+\}|.)|[^'\\\r\n])'/u.exec(source.slice(i)) : null;
    const raw = source[i] === "r" && !/[\p{L}\p{N}_']/u.test(source[i - 1] ?? "") ? /^r(#+)?"/.exec(source.slice(i)) : null;
    if (raw) {
      const end = '"' + (raw[1] ?? "");
      const offset = source.indexOf(end, i + raw[0].length);
      closed = offset >= 0;
      i = offset < 0 ? source.length : offset + end.length;
    } else if (source.startsWith("--", i)) {
      while (i < source.length && source[i] !== "\n") i++;
      comments.push({ start, end: i });
      trivia.push({ start, end: i });
    } else if (source.startsWith("/-", i)) {
      let depth = 1;
      i += 2;
      while (i < source.length && depth) {
        if (source.startsWith("/-", i)) { depth++; i += 2; }
        else if (source.startsWith("-/", i)) { depth--; i += 2; }
        else i++;
      }
      closed = depth === 0;
      if (closed) { comments.push({ start, end: i }); trivia.push({ start, end: i }); }
    } else if (/\s/u.test(source[i])) {
      while (i < source.length && /\s/u.test(source[i])) i++;
      trivia.push({ start, end: i });
      continue;
    } else if (character) {
      i += character[0].length;
    } else if (source[i] === '"' || source[i] === "«") {
      const end = source[i++] === "«" ? "»" : '"';
      closed = false;
      while (i < source.length) {
        if (source[i] === "\\" && end === '"') i += 2;
        else if (source[i++] === end) { closed = true; break; }
      }
    } else { i++; continue; }
    blank(start, i);
  }
  return { code: result.join(""), trivia, comments, closed };
}

export function leanCode(source) {
  return leanLex(source).code;
}

// Comments need no proof; whitespace becomes a full-line background only when
// its entire line is trivia, never just the indentation before unfinished code.
export function leanCheckedTrivia(source) {
  const { trivia, comments, closed } = leanLex(source);
  const intervals = [];
  for (const range of trivia) {
    const last = intervals.at(-1);
    if (last?.end === range.start) last.end = range.end;
    else intervals.push({ ...range });
  }
  const position = offset => {
    const before = source.slice(0, offset).split("\n");
    return { line: before.length - 1, character: before.at(-1).length };
  };
  const ranges = comments.map(range => {
    let start = range.start, end = range.end;
    while (start && /[ \t\r]/.test(source[start - 1])) start--;
    while (end < source.length && /[ \t\r]/.test(source[end])) end++;
    return { start: position(start), end: position(end) };
  });
  const lines = [];
  let offset = 0, index = 0;
  for (const [line, text] of source.split("\n").entries()) {
    while (index < intervals.length && intervals[index].end < offset) index++;
    const range = intervals[index];
    if (text.length ? range?.start <= offset && range.end >= offset + text.length
      : offset === source.length ? closed : range?.start <= offset && range.end > offset) lines.push(line);
    offset += text.length + 1;
  }
  return { ranges, lines };
}

// Only Lean's checked terms can cover code; punctuation joins checked binders.
export function leanCheckedRegions(source, checked, binders = [], holes = [], errors = []) {
  const lines = source.split("\n"), starts = [];
  let length = 0;
  for (const line of lines) { starts.push(length); length += line.length + 1; }
  const offset = position => starts[position.line] + position.character;
  const interval = range => ({ start: offset(range.start), end: offset(range.end) });
  const open = holes.map(interval), failed = errors.map(interval);
  const valid = range => range.end > range.start &&
    !open.some(hole => range.start < hole.end && hole.start < range.end) &&
    !failed.some(error => range.start <= error.start && range.end >= error.end);
  const coverage = checked.map(interval).filter(valid);
  const merge = ranges => {
    const result = [];
    for (const range of ranges.sort((a, b) => a.start - b.start || b.end - a.end)) {
      const last = result.at(-1);
      if (last && (range.start <= last.end || /^\s*$/.test(source.slice(last.end, range.start)))) last.end = Math.max(last.end, range.end);
      else result.push({ ...range });
    }
    return result;
  };
  for (const binder of binders.map(interval).filter(valid)) {
    let remaining = source.slice(binder.start, binder.end).split("");
    for (const range of coverage) {
      for (let i = Math.max(binder.start, range.start); i < Math.min(binder.end, range.end); i++) remaining[i - binder.start] = " ";
    }
    if (/^[\s()[\]{}:⦃⦄,=]*$/u.test(remaining.join(""))) coverage.push(binder);
  }
  const trivia = leanCheckedTrivia(source);
  const merged = merge([...coverage, ...trivia.ranges.map(interval)]);
  const position = value => {
    let line = 0;
    while (line + 1 < starts.length && starts[line + 1] <= value) line++;
    return { line, character: value - starts[line] };
  };
  const whole = new Set(trivia.lines);
  for (const [line, text] of lines.entries()) {
    if (!text.trim()) continue;
    const first = starts[line] + text.search(/\S/u), end = starts[line] + text.trimEnd().length;
    if (merged.some(range => range.start <= first && range.end >= end)) whole.add(line);
  }
  return { ranges: merged.map(range => ({ start: position(range.start), end: position(range.end) })), lines: [...whole].sort((a, b) => a - b) };
}

export function leanHoles(source) {
  const code = leanCode(source), holes = [];
  for (const match of code.matchAll(/(?<![\p{L}\p{N}_'.!?])(?:(?:sorry|admit)(?![\p{L}\p{N}_'!?])|\?[\p{L}\p{N}_']+)/gu)) {
    const before = source.slice(0, match.index).split("\n");
    const start = { line: before.length - 1, character: before.at(-1).length };
    holes.push({ start, end: { ...start, character: start.character + match[0].length } });
  }
  return holes;
}

export function leanImports(source) {
  return leanImportEntries(source).map(entry => entry.name);
}

export function leanImportEntries(source) {
  const entries = [];
  for (const match of leanCode(source).matchAll(/^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)/gm)) {
    for (const name of match[1].matchAll(/\S+/g)) {
      if (["all", "meta", "public", "private"].includes(name[0])) continue;
      const offset = match.index + match[0].length - match[1].length + name.index;
      const before = source.slice(0, offset).split("\n");
      const start = { line: before.length - 1, character: before.at(-1).length };
      entries.push({ name: name[0], range: { start, end: { ...start, character: start.character + name[0].length } } });
    }
  }
  return entries;
}

export function leanDependencyImport(source, files, current, dependency) {
  return leanImportEntries(source).find(entry => leanDependencies(files, `import ${entry.name}`, current).some(module => module.filename === dependency));
}

// Only imported workspace modules are built; unrelated exercise files stay independent.
export function leanDependencies(files, source, current) {
  const result = [], visiting = new Set([current]), visited = new Set();
  const visit = name => {
    const filename = name.replaceAll(".", "/") + ".lean";
    if (!Object.hasOwn(files, filename)) return;
    if (visiting.has(filename)) throw new Error(`Cyclic Lean import: ${filename}`);
    if (visited.has(filename)) return;
    visiting.add(filename);
    for (const imported of leanImports(files[filename])) visit(imported);
    visiting.delete(filename);
    visited.add(filename);
    result.push({ filename, source: files[filename] });
  };
  for (const name of leanImports(source)) visit(name);
  return result;
}
