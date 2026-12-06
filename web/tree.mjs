import { newSourceFile, sourceFilename, relativePath } from "./projects.mjs";

const join = (parent, name) => parent ? `${parent}/${name}` : name;
const folderKey = (projectId, prefix) => projectId ? `${projectId}:${prefix.slice(0, -1)}` : prefix === "examples/" ? "examples" : `loose:${prefix}`;

function uniqueName(parent, key, name, file = false) {
  let candidate = name, number = 2;
  const dot = file ? name.lastIndexOf(".") : -1;
  const stem = dot > 0 ? name.slice(0, dot) : name, suffix = dot > 0 ? name.slice(dot) : "";
  const reserved = candidate => Object.entries(parent.names).some(([owner, entry]) => owner !== key && entry.parent === parent.key && entry.label === candidate);
  while (parent.children.some(child => child.label === candidate) || reserved(candidate)) candidate = `${stem} (${number++})${suffix}`;
  parent.names[key] = { parent: parent.key, label: candidate };
  return candidate;
}

function folder(parent, key, label, projectId = null, prefix = "") {
  let node = parent?.children.find(child => child.key === key);
  if (node) return node;
  label = parent ? uniqueName(parent, key, parent.names[key]?.label ?? label) : label;
  node = { key, label, path: join(parent?.path, label), projectId, prefix, children: [], names: parent?.names ?? {}, directories: parent?.directories ?? {} };
  if (parent && !(projectId && !prefix)) node.directories[key] = { projectId, prefix };
  if (parent) parent.children.push(node);
  else node.path = "";
  return node;
}

// Origins describe individual files; every visible entry uses the same directory tree.
export function workspaceTree(workspace) {
  const root = folder(null, "workspace", "workspace");
  root.names = workspace.treeNames;
  root.directories = workspace.directories;
  const examples = workspace.hideExamples ? null : folder(root, "examples", "examples", null, "examples/");
  const projects = new Map();
  const append = (parent, doc, filename) => {
    const parts = filename.split("/");
    for (let i = 0; i < parts.length - 1; i++) {
      const prefix = parent.prefix + parts[i] + "/";
      const key = folderKey(parent.projectId, prefix);
      parent = folder(parent, key, parts[i], parent.projectId, prefix);
    }
    const label = uniqueName(parent, doc.id, root.names[doc.id]?.label ?? parts.at(-1), true);
    parent.children.push({ key: doc.id, id: doc.id, label, path: join(parent.path, label) });
  };
  for (const project of Object.values(workspace.projects)) {
    if (project.example && !examples) continue;
    const parent = folder(project.example ? examples : root, project.id,
      project.example || project.label.split("/").filter(Boolean).at(-1) || "folder", project.id);
    projects.set(project.id, parent);
    for (const name of Object.keys(project.files)) {
      const id = workspace.projectDocument(project.id, name);
      append(parent, workspace.documents[id], name);
    }
  }
  for (const doc of Object.values(workspace.documents))
    if (!doc.projectId && (!doc.example || examples)) append(doc.example ? examples : root, doc, doc.filename);
  for (const entry of Object.values(workspace.directories)) {
    let parent = entry.projectId ? projects.get(entry.projectId) : root;
    if (!parent) continue;
    let prefix = "";
    for (const part of entry.prefix.split("/").filter(Boolean)) {
      prefix += part + "/";
      const key = folderKey(entry.projectId, prefix);
      parent = folder(parent, key, part, entry.projectId, prefix);
    }
  }
  const sort = node => {
    node.children.sort((a, b) => Number(!!b.children) - Number(!!a.children) || a.label.localeCompare(b.label));
    for (const child of node.children) if (child.children) sort(child);
  };
  sort(root);
  const present = new Set();
  const remember = node => { present.add(node.key); for (const child of node.children ?? []) remember(child); };
  remember(root);
  for (const key of Object.keys(root.names)) if (!present.has(key)) delete root.names[key];
  return root;
}

export function treeFolders(root) {
  return [root, ...root.children.filter(node => node.children).flatMap(treeFolders)];
}

export function documentFolder(root, id) {
  return treeFolders(root).find(node => node.children.some(child => child.id === id));
}

export function documentNode(root, id) {
  return documentFolder(root, id)?.children.find(child => child.id === id);
}

const hasManifest = folder => folder.children.some(child => child.label === "ccgo.mod" && child.id);

// The nearest ccgo.mod defines a module, including for files created at the root.
export function documentModule(workspace, id) {
  const root = workspaceTree(workspace), file = documentNode(root, id);
  if (!file) return null;
  if (file.label.endsWith(".lean")) {
    const doc = workspace.documents[id], folders = treeFolders(root);
    const config = folders.filter(node => node.children.some(child => ["lean-toolchain", "lakefile.lean", "lakefile.toml"].includes(child.label)) && (!node.path || file.path.startsWith(node.path + "/")))
      .sort((a, b) => b.path.length - a.path.length)[0];
    const folder = config ?? folders.find(node => doc.projectId && node.projectId === doc.projectId && !node.prefix) ?? documentFolder(root, id);
    const files = Object.fromEntries(folderEntries(workspace, folder).filter(entry => entry.name.endsWith(".lean")).map(entry => [entry.name.slice(folder.label.length + 1), entry.source]));
    return { path: folder.path, files, filename: file.path.slice(folder.path ? folder.path.length + 1 : 0) };
  }
  const folder = treeFolders(root).filter(node => hasManifest(node) && (!node.path || file.path.startsWith(node.path + "/")))
    .sort((a, b) => b.path.length - a.path.length)[0];
  if (!folder) return null;
  const files = {};
  const visit = (node, prefix = "") => {
    for (const child of node.children) {
      const name = prefix + child.label;
      if (!child.children) files[name] = workspace.source(child.id);
      else if (!hasManifest(child)) visit(child, name + "/");
    }
  };
  visit(folder);
  return { path: folder.path, files, filename: file.path.slice(folder.path ? folder.path.length + 1 : 0) };
}

export function folderEntries(workspace, node) {
  const entries = [];
  const visit = (item, path) => {
    if (item.children) {
      entries.push({ name: path + "/", source: "" });
      for (const child of item.children) visit(child, path + "/" + child.label);
    } else entries.push({ name: path, source: workspace.source(item.id) });
  };
  visit(node, node.label);
  return entries;
}

export function createTreeFile(workspace, target, input) {
  const parts = sourceFilename(input).split("/");
  while (parts.length > 1) {
    const next = target.children.find(node => node.label === parts[0]);
    if (!next) break;
    if (!next.children) throw new Error(`${parts[0]} is a file, not a folder.`);
    target = next;
    parts.shift();
  }
  if (parts.length === 1 && target.children.some(node => node.label === parts[0]))
    throw new Error(`${parts[0]} already exists. Choose a different filename.`);
  const project = workspace.projects[target.projectId];
  const files = project?.files ?? Object.fromEntries(Object.values(workspace.documents)
    .filter(doc => !doc.projectId)
    .map(doc => [doc.example ? `examples/${doc.filename}` : doc.filename, workspace.source(doc.id)]));
  const { name, source } = newSourceFile(files, target.prefix + parts.join("/"));
  if (!project) {
    if (name.startsWith("examples/")) workspace.hideExamples = false;
    return workspace.addLoose(name, source);
  }
  const id = `project:${project.id}:${name}`;
  delete workspace.deleted[id];
  project.files[name] = source;
  return workspace.projectDocument(project.id, name);
}

export function createTreeFolder(workspace, target, input) {
  const parts = relativePath(input).split("/");
  for (let i = 0; i < parts.length; i++) {
    const existing = target.children.find(node => node.label === parts[i]);
    if (existing) {
      if (!existing.children) throw new Error(`${parts[i]} is a file, not a folder.`);
      if (i === parts.length - 1) throw new Error(`${parts[i]} already exists.`);
      target = existing;
      continue;
    }
    const prefix = target.prefix + parts[i] + "/";
    const key = folderKey(target.projectId, prefix);
    if (!target.projectId && prefix.startsWith("examples/")) workspace.hideExamples = false;
    workspace.directories[key] = { projectId: target.projectId, prefix };
    target = treeFolders(workspaceTree(workspace)).find(node => node.key === key);
  }
  return target.key;
}

export function removeTreeFolder(workspace, target) {
  if (target.key === "workspace") throw new Error("The workspace root cannot be deleted.");
  if (target.children.length) throw new Error("The folder is not empty.");
  if (target.projectId && !target.prefix) {
    const project = workspace.projects[target.projectId];
    if (project.example) workspace.deletedExampleFolders[project.example] = true;
    delete workspace.projects[target.projectId];
  }
  if (target.key === "examples") workspace.hideExamples = true;
  delete workspace.directories[target.key];
  delete workspace.treeNames[target.key];
}
