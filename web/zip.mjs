const encoder = new TextEncoder();
const crcTable = Uint32Array.from({ length: 256 }, (_, value) => {
  for (let i = 0; i < 8; i++) value = value & 1 ? 0xedb88320 ^ (value >>> 1) : value >>> 1;
  return value >>> 0;
});

function crc32(bytes) {
  let crc = 0xffffffff;
  for (const byte of bytes) crc = crcTable[(crc ^ byte) & 255] ^ (crc >>> 8);
  return (crc ^ 0xffffffff) >>> 0;
}

function record(size, fields) {
  const bytes = new Uint8Array(size), view = new DataView(bytes.buffer);
  for (const [offset, value, width] of fields)
    if (width === 2) view.setUint16(offset, value, true);
    else view.setUint32(offset, value, true);
  return bytes;
}

// ZIP's stored method preserves UTF-8 text exactly and needs no external runtime.
export function zipArchive(entries) {
  if (entries.length > 65535) throw new Error("This folder has too many entries for a ZIP archive.");
  const local = [], central = [], names = new Set();
  let offset = 0, centralSize = 0;
  for (const entry of entries) {
    const path = entry.name.endsWith("/") ? entry.name.slice(0, -1) : entry.name;
    if (!path || /^[A-Za-z]:/.test(path) || path.split("/").some(part => !part || part === "." || part === "..") || /[\\\u0000-\u001f\u007f]/.test(path) || names.has(entry.name))
      throw new Error(`Invalid or duplicate archive path: ${entry.name}`);
    names.add(entry.name);
    const name = encoder.encode(entry.name), data = encoder.encode(entry.source), crc = crc32(data);
    if (name.length > 65535 || offset + 30 + name.length + data.length > 0xffffffff)
      throw new Error("This folder is too large for a ZIP archive.");

    // Both headers carry UTF-8 names, CRCs and sizes; data uses ZIP's stored method.
    local.push(record(30, [[0, 0x04034b50], [4, 20, 2], [6, 0x800, 2], [12, 33, 2],
      [14, crc], [18, data.length], [22, data.length], [26, name.length, 2]]), name, data);
    central.push(record(46, [[0, 0x02014b50], [4, 20, 2], [6, 20, 2], [8, 0x800, 2], [14, 33, 2],
      [16, crc], [20, data.length], [24, data.length], [28, name.length, 2],
      [38, entry.name.endsWith("/") ? 16 : 0], [42, offset]]), name);
    offset += 30 + name.length + data.length;
    centralSize += 46 + name.length;
  }
  if (offset + centralSize > 0xffffffff) throw new Error("This folder is too large for a ZIP archive.");
  const end = record(22, [[0, 0x06054b50], [8, entries.length, 2], [10, entries.length, 2], [12, centralSize], [16, offset]]);
  return new Blob([...local, ...central, end], { type: "application/zip" });
}

export function downloadBlob(blob, filename) {
  const url = URL.createObjectURL(blob), link = document.createElement("a");
  link.href = url;
  link.download = filename;
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}
