export function documentPath(workspace, doc) {
  if (doc.example && workspace.examples?.[doc.example]?.module) return doc.filename;
  if (doc.projectId) {
    const project = workspace.projects[doc.projectId];
    return `${project.example || `projects/${project.id}`}/${doc.filename}`;
  }
  return doc.example ? doc.filename : `files/${doc.id}/${doc.filename}`;
}

export function locationFragment(workspace, location) {
  const doc = workspace.documents[workspace.documentID(location.id)];
  if (!doc) return "#";
  const params = new URLSearchParams({ file: documentPath(workspace, doc) });
  if (location.selection) {
    const [anchorLine, anchorColumn, line, column] = location.selection;
    params.set("line", line);
    params.set("column", column);
    if (anchorLine !== line || anchorColumn !== column) {
      params.set("anchorLine", anchorLine);
      params.set("anchorColumn", anchorColumn);
    }
  }
  return `#${params.toString().replaceAll("%2F", "/")}`;
}

export function resolveFragment(workspace, fragment) {
  const params = new URLSearchParams(fragment.replace(/^#/, ""));
  const file = params.get("file");
  if (!file) return {};
  const documents = Object.values(workspace.documents);
  const exact = documents.find((doc) => documentPath(workspace, doc) === file);
  const legacy = workspace.documents[workspace.documentID(file)];
  const matches = exact || legacy
    ? [exact || legacy]
    : documents.filter((doc) => doc.filename === file);
  if (matches.length !== 1) {
    return {
      error: matches.length
        ? `The file name "${file}" is ambiguous. Use its project/file path.`
        : `The file "${file}" is not in this workspace. Local files must be opened here before their links can be used.`,
    };
  }
  const coordinates = ["anchorLine", "anchorColumn", "line", "column"];
  const values = coordinates.map((name) => params.get(name));
  const invalid = values.some((value) => value !== null && (
    !/^\d+$/.test(value) || !Number.isSafeInteger(Number(value)) || Number(value) < 1
  ));
  if (invalid) {
    return { error: "Link positions use positive, one-based line and column numbers." };
  }
  const line = Number(params.get("line") ?? 1);
  const column = Number(params.get("column") ?? 1);
  const selection = values.some((value) => value !== null)
    ? [Number(params.get("anchorLine") ?? line), Number(params.get("anchorColumn") ?? column), line, column]
    : null;
  return { location: { id: matches[0].id, selection } };
}

export class Navigation {
  constructor(current, restore, changed, links) {
    this.restore = restore;
    this.current = current;
    this.changed = changed;
    this.links = links;
    let saved;
    try {
      saved = JSON.parse(sessionStorage.getItem("ccgo.navigation.v1"));
    } catch {}
    const entry = history.state?.ccgo;
    if (
      saved &&
      entry &&
      saved.session === entry.session &&
      saved.entries?.[entry.index]
    ) {
      this.session = saved.session;
      this.entries = saved.entries;
      this.index = entry.index;
    } else {
      this.session = crypto.randomUUID();
      this.entries = [current()];
      this.index = 0;
    }

    // The caller has already applied the URL, which takes precedence over a saved entry.
    this.entries[this.index] = current();
    this.write(false);
    window.addEventListener("popstate", (event) => {
      if (event.state?.ccgo?.session !== this.session || !this.entries[event.state.ccgo.index]) {
        this.followHash();
        return;
      }
      this.entries[this.index] = this.current();
      this.index = event.state.ccgo.index;
      const target = this.entries[this.index];
      this.restore(target);
      this.entries[this.index] = this.current();
      this.write(false);
    });
    window.addEventListener("hashchange", () => this.followHash());
  }

  followHash() {
    if (window.location.hash === this.links.format(this.entries[this.index])) return;
    const target = this.links.resolve(window.location.hash);
    if (target.error) {
      this.links.invalid(target.error);
      return;
    }
    if (!target.location) return;
    this.entries[this.index] = this.current();
    this.entries.splice(this.index + 1);
    this.restore(target.location);
    this.entries.push(this.current());
    this.index++;

    // Fragment navigation already added a browser entry; attach our state to it.
    this.write(false);
  }

  capture(location = this.current()) {
    this.entries[this.index] = location;
    this.write(false);
  }

  isCurrent(location) {
    return (
      JSON.stringify(location) === JSON.stringify(this.entries[this.index])
    );
  }

  push() {
    const next = this.current();
    if (this.isCurrent(next)) return;
    this.entries.splice(this.index + 1);
    this.entries.push(next);
    this.index++;
    this.write(true);
  }

  write(push) {
    const location = this.entries[this.index];
    const fragment = this.links.format(location);
    const state = {
      ...history.state,
      ccgo: { session: this.session, index: this.index, location },
    };
    history[push ? "pushState" : "replaceState"](state, "", fragment);
    try {
      sessionStorage.setItem(
        "ccgo.navigation.v1",
        JSON.stringify({ session: this.session, entries: this.entries }),
      );
    } catch {}
    this.changed(this.index > 0, this.index < this.entries.length - 1);
  }

  back() {
    history.back();
  }
  forward() {
    history.forward();
  }
}
