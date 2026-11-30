export const projectRoot = "file:///workspace/";

export function sourceName(uri) {
  if (uri.startsWith("file:///projects/"))
    return decodeURI(
      uri.slice("file:///projects/".length).split("/").slice(1).join("/"),
    );
  return decodeURI(
    uri.startsWith(projectRoot)
      ? uri.slice(projectRoot.length)
      : uri.slice(uri.lastIndexOf("/") + 1),
  );
}

export function suggestFilename(files) {
  let name = "untitled.ccgo";
  for (let i = 2; Object.hasOwn(files, name); i++) name = `untitled${i}.ccgo`;
  return name;
}

export function relativePath(input) {
  const name = input.trim();
  if (
    !name ||
    /[\\\u0000-\u001f\u007f]/.test(name) ||
    name.split("/").some((part) => !part || part === "." || part === "..")
  )
    throw new Error(
      "Enter a relative filename or folder path, for example proofs.ccgo or logic/proofs.",
    );
  return name;
}

export function sourceFilename(input) {
  let name = relativePath(input);
  const manifest = name.split("/").at(-1) === "ccgo.mod";
  if (!manifest && !name.endsWith(".ccgo")) name += ".ccgo";
  if (name.split("/").at(-1) === ".ccgo")
    throw new Error("Enter a filename before .ccgo.");
  return name;
}

export function newSourceFile(files, input) {
  const name = sourceFilename(input);
  const manifest = name.split("/").at(-1) === "ccgo.mod";
  if (Object.hasOwn(files, name))
    throw new Error(`${name} already exists. Choose a different filename.`);

  // Match a sibling's package clause when preparing the editable starter text.
  const directory = (path) => path.slice(0, path.lastIndexOf("/") + 1);
  let packageName = "main";
  for (const sibling of Object.keys(files).sort()) {
    if (!sibling.endsWith(".ccgo") || directory(sibling) !== directory(name))
      continue;
    const match = files[sibling].match(
      /^\s*package\s+([\p{L}_][\p{L}\p{Nd}_]*)/mu,
    );
    if (match) {
      packageName = match[1];
      break;
    }
  }
  const source = manifest ? "module playground\n" : `package ${packageName}\n\n`;
  const encoder = new TextEncoder();
  const size = Object.values(files).reduce(
    (sum, text) => sum + encoder.encode(text).byteLength,
    encoder.encode(source).byteLength,
  );
  if (size > 32 * 1024 * 1024)
    throw new Error("Project exceeds the 32 MiB limit.");
  return { name, source };
}

// Folder uploads include the selected directory's name as their first component.
export async function readProject(files) {
  const sources = {};
  let total = 0;
  let root;
  for (const file of files) {
    const [directory, ...parts] = file.webkitRelativePath.split("/");
    const name = parts.join("/");
    if (!directory || !name || (root && directory !== root))
      throw new Error("Select one project folder containing ccgo.mod.");
    root = directory;
    if (parts.some((part) => [".git", "node_modules"].includes(part))) continue;
    if (name !== "ccgo.mod" && !name.endsWith(".ccgo")) continue;
    if (file.size > 8 * 1024 * 1024)
      throw new Error(`${name} exceeds the 8 MiB file limit.`);
    total += file.size;
    if (total > 32 * 1024 * 1024)
      throw new Error("Project exceeds the 32 MiB limit.");
    sources[name] = await file.text();
  }
  if (!Object.hasOwn(sources, "ccgo.mod"))
    throw new Error("The selected folder must contain ccgo.mod at its root.");
  return sources;
}
