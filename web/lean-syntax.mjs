// One lexical pass supplies imports, holes and independently checked trivia.
export function leanLex(source) {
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

