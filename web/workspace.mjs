async function isOriginalExample(doc, previousVersions) {
  if (doc.exampleSource !== undefined) return doc.source === doc.exampleSource;
  if (!previousVersions?.length || !crypto.subtle) return false;
  const digest = await crypto.subtle.digest(
    "SHA-256",
    new TextEncoder().encode(doc.source),
  );
  const version = Array.from(new Uint8Array(digest), (byte) =>
    byte.toString(16).padStart(2, "0"),
  ).join("");
  return previousVersions.includes(version);
}

// Source text belongs to documents and projects; editor models retain undo in memory.
export class Workspace {
  constructor(saved, legacy, tutorial) {
    this.documents = saved?.documents ?? {};
    this.projects = saved?.projects ?? {};
    this.aliases = saved?.aliases ?? {};
    this.deleted = saved?.deleted ?? {};
    this.treeNames = saved?.treeNames ?? {};
    this.directories = saved?.directories ?? {};
    this.deletedExampleFolders = saved?.deletedExampleFolders ?? {};
    this.hideExamples = saved?.hideExamples ?? false;
    this.tabs = [...new Set(saved?.tabs?.filter((id) => this.documents[id]))];
    this.active = saved?.active ?? null;
    this.currentProject = saved?.currentProject ?? null;
    this.lastLoose = saved?.lastLoose ?? null;
    if (!saved) {
      const draft = legacy?.draft ?? legacy;
      const id = draft?.example
        ? `example:${draft.example}`
        : draft?.source
          ? "draft"
          : "example:tutorial";
      this.documents[id] = {
        id,
        source: draft?.source ?? tutorial.source,
        filename: draft?.filename || tutorial.filename,
        example: draft?.example ?? (draft?.source ? "" : tutorial.example),
        position: draft?.position,
      };
      this.open(id);
      if (legacy?.project?.files) {
        const project = this.addProject(legacy.project.files, "Project");
        if (
          legacy.activeFile &&
          project.files[legacy.activeFile] !== undefined
        ) {
          const file = this.projectDocument(project.id, legacy.activeFile);
          this.documents[file].position = legacy.position;
          this.open(file);
        }
      }
    }
    if (!this.documents[this.active]) this.active = this.tabs.at(-1) ?? null;
  }

  get document() {
    return this.documents[this.active] ?? null;
  }
  get project() {
    return (
      this.projects[this.document?.projectId ?? this.currentProject] ?? null
    );
  }

  open(id) {
    id = this.documentID(id);
    if (!this.documents[id]) return false;
    if (!this.tabs.includes(id)) this.tabs.push(id);
    this.active = id;
    if (this.document.projectId) this.currentProject = this.document.projectId;
    else this.lastLoose = id;
    return true;
  }

  close(id) {
    const index = this.tabs.indexOf(id);
    if (index < 0) return;
    this.tabs.splice(index, 1);
    if (this.active === id)
      this.active = this.tabs[Math.min(index, this.tabs.length - 1)] ?? null;
    if (this.tabs.length === 0) this.currentProject = null;
  }

  addLoose(filename, source, example = "", id) {
    id ??=
      Object.values(this.documents).find(
        (doc) =>
          !doc.projectId &&
          !doc.example &&
          doc.filename === filename &&
          doc.source === source,
      )?.id ?? crypto.randomUUID();
    this.documents[id] ??= { id, filename, source, example };
    return id;
  }

  documentID(id) {
    while (this.aliases[id]) id = this.aliases[id];
    return id;
  }

  async updateExamples(examples, retiredExamples = {}) {
    let retiredActive = false;
    for (const doc of Object.values(this.documents)) {
      if (!doc.example) continue;
      const example = examples[doc.example];
      if (example?.files || (!example && !Object.hasOwn(retiredExamples, doc.example)))
        continue;
      const unchanged = await isOriginalExample(
        { ...doc, source: this.source(doc.id) },
        example?.previousVersions ?? retiredExamples[doc.example],
      );

      // Remove original demos; retain every edited or unrecognized copy as a personal file.
      if (!example) {
        if (unchanged) {
          retiredActive ||= this.active === doc.id;
          if (this.lastLoose === doc.id) this.lastLoose = null;
          if (doc.projectId) delete this.projects[doc.projectId].files[doc.filename];
          delete this.documents[doc.id];
        } else {
          doc.example = "";
          delete doc.exampleSource;
        }
        continue;
      }
      if (unchanged || this.source(doc.id) === example.source) {
        this.setSource(doc.id, example.source);
        doc.exampleSource = example.source;
      }
    }
    this.tabs = this.tabs.filter((id) => this.documents[id]);
    if (retiredActive && !this.deleted["example:tutorial"]) {
      const tutorial = examples.tutorial;
      const id = this.addLoose(tutorial.filename, tutorial.source, "tutorial", "example:tutorial");
      this.open(id);
    } else if (!this.documents[this.active]) {
      this.active = this.tabs.at(-1) ?? null;
    }
  }

  addExamples(examples) {
    this.examples = Object.fromEntries(Object.entries(examples).map(([key, example]) => [key,
      example.module ? { ...example, files: { "ccgo.mod": `module ${example.module}\n`, [example.filename]: example.source } } : example,
    ]));
    if (this.hideExamples) return;
    for (const [key, example] of Object.entries(examples)) {
      if (this.deletedExampleFolders[key]) continue;
      if (!example.files) {
        if (this.deleted[`example:${key}`]) continue;
        const id = this.addLoose(
          example.filename ?? `${key}.ccgo`,
          example.source,
          key,
          `example:${key}`,
        );
        const doc = this.documents[id];
        doc.example = key;
        if (this.source(id) === example.source) doc.exampleSource ??= example.source;
        if (example.module) {
          const projectId = `module:${key}`, manifestId = `project:${projectId}:ccgo.mod`;
          const manifestSource = this.examples[key].files["ccgo.mod"];
          const project = this.projects[projectId] ?? { id: projectId, label: key, example: key, files: {} };
          project.files[doc.filename] ??= this.source(id);
          this.examples[key].files = { "ccgo.mod": manifestSource, [doc.filename]: example.source };
          if (!this.deleted[manifestId]) project.files["ccgo.mod"] ??= manifestSource;
          this.projects[projectId] = project;
          doc.projectId = projectId;
          delete doc.source;
          if (Object.hasOwn(project.files, "ccgo.mod")) {
            const manifest = this.documents[this.projectDocument(projectId, "ccgo.mod")];
            manifest.exampleSource ??= manifestSource;
          }
        }
        continue;
      }

      // Adopt the old demo project so edits and navigation keep their identities.
      const candidates = Object.values(this.projects).filter(
        (project) =>
          project.example === key ||
          (project.files["ccgo.mod"] === example.files["ccgo.mod"] &&
            Object.keys(example.files).every((name) =>
              Object.hasOwn(project.files, name),
            )),
      );
      const project = candidates[0] ?? {
        id: `example:${key}`,
        label: key,
        files: {},
      };

      // Rename saved lesson files before refreshing their bundled sources.
      for (const [before, after] of Object.entries(example.renamedFiles ?? {})) {
        const oldId = `project:${project.id}:${before}`;
        const newId = `project:${project.id}:${after}`;
        this.aliases[`${key}/${before}`] = newId;
        if (Object.hasOwn(project.files, after)) continue;
        if (this.deleted[oldId]) {
          this.deleted[newId] = true;
          delete this.deleted[oldId];
        }
        if (this.deleted[newId] || !Object.hasOwn(project.files, before)) continue;
        project.files[after] = project.files[before];
        delete project.files[before];
        this.documents[newId] = { ...this.documents[oldId], id: newId, projectId: project.id, filename: after };
        delete this.documents[oldId];
        delete this.treeNames[oldId];
        this.aliases[oldId] = newId;
      }

      project.files = { ...example.files, ...project.files };
      for (const name of Object.keys(project.files))
        if (this.deleted[`project:${project.id}:${name}`]) delete project.files[name];
      project.example = key;
      this.projects[project.id] = project;
      for (const name of Object.keys(project.files)) {
        const doc = this.documents[this.projectDocument(project.id, name)];
        const original = example.files[name];
        if (original === undefined) continue;
        if (project.files[name] === doc.exampleSource) project.files[name] = original;
        if (project.files[name] === original) doc.exampleSource = original;
      }

      // Introduce the companion tab once; retain later tab closes and the active editor.
      if (candidates.length === 0 && example.openByDefault) {
        const tabs = example.openByDefault
          .filter((name) => Object.hasOwn(project.files, name))
          .map((name) => this.projectDocument(project.id, name));
        const tutorial = this.tabs.indexOf("example:tutorial");
        this.tabs.splice(tutorial < 0 ? this.tabs.length : tutorial + 1, 0, ...tabs);
      }

      // Collapse identical old copies; keep every project with different edits.
      for (const duplicate of candidates.slice(1)) {
        const names = Object.keys(project.files);
        if (
          names.length !== Object.keys(duplicate.files).length ||
          names.some((name) => project.files[name] !== duplicate.files[name])
        )
          continue;
        for (const doc of Object.values(this.documents)) {
          if (doc.projectId !== duplicate.id) continue;
          const target = this.projectDocument(project.id, doc.filename);
          if (doc.id === this.active)
            Object.assign(this.documents[target], {
              view: doc.view,
              position: doc.position,
            });
          this.aliases[doc.id] = target;
          delete this.documents[doc.id];
        }
        if (this.currentProject === duplicate.id)
          this.currentProject = project.id;
        delete this.projects[duplicate.id];
      }
    }
    this.tabs = [...new Set(this.tabs.map((id) => this.documentID(id)))];
    this.active = this.documentID(this.active);
  }

  addProject(files, label) {
    const id = crypto.randomUUID();
    const project = { id, label, files };
    this.projects[id] = project;
    this.currentProject = id;
    for (const name of Object.keys(files)) this.projectDocument(id, name);
    return project;
  }

  projectDocument(projectId, filename) {
    const existing = Object.values(this.documents).find(doc => doc.projectId === projectId && doc.filename === filename);
    if (existing) return existing.id;
    const id = `project:${projectId}:${filename}`;
    this.documents[id] ??= { id, filename, projectId, example: "" };
    return id;
  }

  remove(id) {
    const doc = this.documents[id];
    if (!doc) return;
    this.close(id);
    if (doc.projectId) delete this.projects[doc.projectId].files[doc.filename];
    this.deleted[id] = true;
    delete this.documents[id];
    delete this.treeNames[id];
    if (this.lastLoose === id) this.lastLoose = null;
  }

  source(id = this.active) {
    const doc = this.documents[id];
    return doc?.projectId
      ? this.projects[doc.projectId].files[doc.filename]
      : (doc?.source ?? "");
  }

  update(source, view) {
    const doc = this.document;
    if (!doc) return;
    this.setSource(doc.id, source);
    doc.view = view;
  }

  setSource(id, source) {
    const doc = this.documents[id];
    if (doc.projectId)
      this.projects[doc.projectId].files[doc.filename] = source;
    else doc.source = source;
    const state = this.exampleState(id);
    if (state && source === state.original) doc.exampleSource = state.original;
  }

  exampleState(id = this.active) {
    const doc = this.documents[id];
    if (!doc) return null;
    const example = this.examples?.[doc.example || this.projects[doc.projectId]?.example];
    const original = example?.files ? example.files[doc.filename] : example?.source;
    if (typeof original !== "string") return null;
    const source = this.source(id), base = doc.exampleSource;
    const changed = source !== original;
    return { original, source, base, changed, updated: changed && base !== undefined && base !== original };
  }

  // Copies live at the root, outside the example's source directory.
  applyExample(id, source, keepCopy) {
    const state = this.exampleState(id);
    if (!state) throw new Error("This file is not a bundled example.");
    const doc = this.documents[id];
    let copy = null;
    if (keepCopy) {
      const basename = doc.filename.split("/").at(-1), dot = basename.lastIndexOf(".");
      const stem = dot > 0 ? basename.slice(0, dot) : basename, extension = dot > 0 ? basename.slice(dot) : "";
      let name = `${stem}-copy${extension}`, suffix = 2;
      const names = new Set(Object.values(this.documents).map(doc => doc.filename));
      while (names.has(name)) name = `${stem}-copy-${suffix++}${extension}`;
      const rootModule = Object.values(this.documents).some(doc => !doc.projectId && doc.filename === "ccgo.mod");
      if (rootModule) {
        const project = this.addProject({ "ccgo.mod": "module copy\n", [name]: state.source }, name.slice(0, name.length - extension.length));
        copy = this.projectDocument(project.id, name);
      } else copy = this.addLoose(name, state.source);
      this.tabs.splice(this.tabs.indexOf(id) + 1, 0, copy);
    }
    this.setSource(id, source);
    doc.exampleSource = state.original;
    return copy;
  }

  snapshot() {
    return {
      documents: this.documents,
      projects: this.projects,
      aliases: this.aliases,
      deleted: this.deleted,
      treeNames: this.treeNames,
      directories: this.directories,
      deletedExampleFolders: this.deletedExampleFolders,
      hideExamples: this.hideExamples,
      tabs: this.tabs,
      active: this.active,
      currentProject: this.currentProject,
      lastLoose: this.lastLoose,
    };
  }
}
