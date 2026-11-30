export class FileNavigation {
  constructor(tree, tabs, open, close, folders, saveFolders, scrollbar) {
    this.tree = tree;
    this.tabs = tabs;
    this.open = open;
    this.close = close;
    this.folders = folders;
    this.saveFolders = saveFolders;

    // Keep overflow hints current without changing the active editor.
    this.updateTabScroll = () => {
      const extent = Math.max(0, tabs.scrollWidth - tabs.clientWidth);
      scrollbar.hidden = extent <= 1;
      scrollbar.max = extent;
      scrollbar.value = tabs.scrollLeft;
      if (extent > 1)
        scrollbar.style.setProperty(
          "--thumb-width",
          `${Math.max(24, tabs.clientWidth ** 2 / tabs.scrollWidth)}px`,
        );
      tabs.parentElement.toggleAttribute(
        "data-scroll-left",
        tabs.scrollLeft > 1,
      );
      tabs.parentElement.toggleAttribute(
        "data-scroll-right",
        tabs.scrollLeft + tabs.clientWidth < tabs.scrollWidth - 1,
      );
    };
    scrollbar.oninput = () => {
      tabs.scrollLeft = Number(scrollbar.value);
      this.updateTabScroll();
    };
    tabs.addEventListener("scroll", this.updateTabScroll);
    new ResizeObserver(() => this.revealActiveTab()).observe(
      tabs.parentElement,
    );
    tree.onkeydown = (event) => {
      const items = [...tree.querySelectorAll('[role="treeitem"]')].filter(
        (item) => item.getClientRects().length,
      );
      const index = items.indexOf(document.activeElement);
      if (index < 0) return;
      const item = items[index];
      if (event.key === "ArrowDown" || event.key === "ArrowUp") {
        event.preventDefault();
        items[
          Math.max(
            0,
            Math.min(
              items.length - 1,
              index + (event.key === "ArrowDown" ? 1 : -1),
            ),
          )
        ].focus();
      } else if (event.key === "ArrowRight" && item.tagName === "SUMMARY") {
        event.preventDefault();
        if (!item.parentElement.open) item.parentElement.open = true;
        else items[index + 1]?.focus();
      } else if (event.key === "ArrowLeft") {
        event.preventDefault();
        if (item.tagName === "SUMMARY" && item.parentElement.open)
          item.parentElement.open = false;
        else
          (item.tagName === "SUMMARY"
            ? item.parentElement.parentElement
            : item.parentElement
          )
            .closest("details")
            ?.querySelector("summary")
            ?.focus();
      } else if (event.key === "Home" || event.key === "End") {
        event.preventDefault();
        items[event.key === "Home" ? 0 : items.length - 1]?.focus();
      }
    };
    tabs.onkeydown = (event) => {
      if (!["ArrowLeft", "ArrowRight", "Home", "End"].includes(event.key))
        return;
      const items = [...tabs.querySelectorAll('[role="tab"]')];
      const index = items.indexOf(document.activeElement);
      if (index < 0) return;
      event.preventDefault();
      const next =
        event.key === "Home"
          ? 0
          : event.key === "End"
            ? items.length - 1
            : (index + (event.key === "ArrowRight" ? 1 : -1) + items.length) %
              items.length;
      items[next].click();
      tabs.querySelector('[aria-selected="true"]')?.focus();
    };
  }

  revealActiveTab() {
    const active = this.tabs.querySelector(".editor-tab.active");
    if (active) {
      const end = active.offsetLeft + active.offsetWidth;
      if (active.offsetLeft < this.tabs.scrollLeft)
        this.tabs.scrollLeft = active.offsetLeft;
      else if (end > this.tabs.scrollLeft + this.tabs.clientWidth)
        this.tabs.scrollLeft = end - this.tabs.clientWidth;
    }
    this.updateTabScroll();
  }

  folder(key, label, content) {
    const node = document.createElement("details");
    node.open = this.folders[key] ?? true;
    const heading = document.createElement("summary");
    heading.setAttribute("role", "treeitem");
    heading.tabIndex = 0;
    heading.textContent = label;
    heading.setAttribute("aria-expanded", String(node.open));
    node.ontoggle = () => {
      if (!node.isConnected) return;
      this.folders[key] = node.open;
      heading.setAttribute("aria-expanded", String(node.open));
      this.saveFolders(this.folders);
    };
    const group = document.createElement("div");
    group.setAttribute("role", "group");
    group.append(...content);
    node.append(heading, group);
    return node;
  }

  // Reveal ancestors for explicit source jumps; tab switches keep their state.
  reveal(workspace, doc) {
    const project = workspace.projects[doc.projectId];
    const keys = doc.projectId
      ? [doc.projectId, ...(project.example ? ["examples"] : [])]
      : [doc.example ? "examples" : "loose"];
    const parts = doc.filename.split("/");
    for (let i = 1; i < parts.length; i++)
      keys.push(`${doc.projectId}:${parts.slice(0, i).join("/")}`);
    for (const key of keys) this.folders[key] = true;
    this.saveFolders(this.folders);
  }

  render(workspace) {
    const fileButton = (doc, label) => {
      const button = document.createElement("button");
      button.className = "explorer-file";
      button.textContent = label;
      button.setAttribute("aria-label", label);
      button.dataset.documentId = doc.id;
      const indicator = document.createElement("span");
      indicator.className = "example-modified-indicator";
      indicator.title = "Differs from the current original";
      indicator.setAttribute("aria-hidden", "true");
      button.prepend(indicator);
      button.title = doc.filename;
      button.setAttribute("role", "treeitem");
      button.setAttribute("aria-selected", String(doc.id === workspace.active));
      button.onclick = () => this.open(doc.id);
      return button;
    };
    const build = (files, prefix = "") => {
      const children = new Map();
      for (const doc of files) {
        const relative = doc.filename.slice(prefix.length);
        const part = relative.split("/")[0];
        if (!children.has(part)) children.set(part, []);
        children.get(part).push(doc);
      }
      return [...children]
        .sort(([a], [b]) => a.localeCompare(b))
        .map(([part, docs]) => {
          if (docs[0].filename !== prefix + part)
            return this.folder(
              `${docs[0].projectId}:${prefix}${part}`,
              part,
              build(docs, `${prefix}${part}/`),
            );
          return fileButton(docs[0], part);
        });
    };
    const roots = [];
    const documents = Object.values(workspace.documents);
    const projectLabels = new Map();
    for (const project of Object.values(workspace.projects)) {
      const same = Object.values(workspace.projects).filter(
        (other) => other.label === project.label,
      );
      const suffix = same.length > 1 ? ` (${same.indexOf(project) + 1})` : "";
      projectLabels.set(project.id, project.label + suffix);
    }
    const projectFolder = (project) =>
      this.folder(
        project.id,
        project.example ?? projectLabels.get(project.id),
        build(documents.filter((doc) => doc.projectId === project.id)),
      );
    const exampleFiles = documents.filter(
      (doc) => !doc.projectId && doc.example,
    );
    const exampleProjects = Object.values(workspace.projects).filter(
      (project) => project.example,
    );
    roots.push(
      this.folder("examples", "Examples", [
        ...exampleFiles.map((doc) => fileButton(doc, doc.filename)),
        ...exampleProjects.map(projectFolder),
      ]),
    );
    const loose = documents.filter((doc) => !doc.projectId && !doc.example);
    if (loose.length)
      roots.push(
        this.folder(
          "loose",
          "Files",
          loose.map((doc) => fileButton(doc, doc.filename)),
        ),
      );
    for (const project of Object.values(workspace.projects))
      if (!project.example) roots.push(projectFolder(project));
    this.tree.replaceChildren(...roots);
    this.updateExampleMarkers(workspace);
    const tabs = workspace.tabs.map((id) => {
      const doc = workspace.documents[id];
      const wrapper = document.createElement("div");
      wrapper.className = "editor-tab";
      wrapper.classList.toggle("active", id === workspace.active);
      const button = document.createElement("button");
      button.setAttribute("role", "tab");
      button.setAttribute("aria-controls", "editor");
      button.setAttribute("aria-selected", String(id === workspace.active));
      button.tabIndex = id === workspace.active ? 0 : -1;
      const basename = doc.filename.split("/").at(-1);
      const same = workspace.tabs
        .map((id) => workspace.documents[id])
        .filter((other) => other.filename.split("/").at(-1) === basename);
      const label = same.some(
        (other) => other.id !== id && other.filename === doc.filename,
      )
        ? `${doc.filename} · ${doc.projectId ? projectLabels.get(doc.projectId) : `file ${same.indexOf(doc) + 1}`}`
        : same.length > 1
          ? doc.filename
          : basename;
      button.textContent = label;
      button.title = doc.projectId
        ? `${projectLabels.get(doc.projectId)}/${doc.filename}`
        : doc.filename;
      button.onclick = () => this.open(id);
      const close = document.createElement("button");
      close.className = "close-tab";
      close.setAttribute("aria-label", `Close ${doc.filename}`);
      close.textContent = "×";
      close.onclick = () => this.close(id);
      wrapper.append(button, close);
      return wrapper;
    });
    this.tabs.replaceChildren(...tabs);
    this.revealActiveTab();
  }

  updateExampleMarkers(workspace) {
    for (const file of this.tree.querySelectorAll(".explorer-file")) {
      const state = workspace.exampleState(file.dataset.documentId);
      const indicator = file.querySelector(".example-modified-indicator");
      if (indicator.hidden !== !state?.changed) indicator.hidden = !state?.changed;
    }
  }
}
