export const projectRoot = "file:///workspace/";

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
