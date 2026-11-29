// Source text belongs to documents and projects; editor models retain undo in memory.
export class Workspace {
  constructor(saved, legacy, tutorial) {
    this.documents = saved?.documents ?? {};
    this.projects = saved?.projects ?? {};
    this.tabs = saved?.tabs?.filter((id) => this.documents[id]) ?? [];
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
        if (legacy.activeFile && project.files[legacy.activeFile] !== undefined) {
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
  }

  addLoose(filename, source, example = "", id = crypto.randomUUID()) {
    this.documents[id] ??= { id, filename, source, example };
    return id;
  }

  addProject(files, label) {
    const id = crypto.randomUUID();
    const project = { id, label, files };
    this.projects[id] = project;
    this.currentProject = id;
    for (const name of Object.keys(files))
      if (name.endsWith(".ccgo")) this.projectDocument(id, name);
    return project;
  }

  projectDocument(projectId, filename) {
    const id = `project:${projectId}:${filename}`;
    this.documents[id] ??= { id, filename, projectId, example: "" };
    return id;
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
    if (doc.projectId)
      this.projects[doc.projectId].files[doc.filename] = source;
    else doc.source = source;
    doc.view = view;
  }

  snapshot() {
    return {
      documents: this.documents,
      projects: this.projects,
      tabs: this.tabs,
      active: this.active,
      currentProject: this.currentProject,
      lastLoose: this.lastLoose,
    };
  }
}
