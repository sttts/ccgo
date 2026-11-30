import { workspaceTree, treeFolders, documentFolder, documentNode } from "./tree.mjs";

export class FileNavigation {
  constructor(tree, tabs, open, close, folders, saveFolders, scrollbar, selectionChanged) {
    this.tree = tree;
    this.tabs = tabs;
    this.open = open;
    this.close = close;
    this.folders = folders;
    this.saveFolders = saveFolders;
    this.selectionChanged = selectionChanged;
    tree.onclick = event => { if (event.target === tree) this.selectRoot(); };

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
        (item) => !item.closest('details:not([open]) > [role="group"]'),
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

  folder(item, content) {
    const node = document.createElement("details");
    node.open = this.folders[item.key] ?? true;
    node.dataset.folderKey = item.key;
    const heading = document.createElement("summary");
    heading.setAttribute("role", "treeitem");
    heading.setAttribute("aria-label", item.label);
    heading.title = item.path || "/";
    heading.dataset.treePath = item.path;
    heading.tabIndex = 0;
    const label = document.createElement("span");
    label.className = "tree-label";
    label.textContent = item.label;
    heading.append(label);
    heading.dataset.selectionKey = item.key;
    heading.setAttribute("aria-expanded", String(node.open));
    heading.onfocus = heading.onclick = () => this.select(item.key);
    node.ontoggle = () => {
      if (!node.isConnected) return;
      this.folders[item.key] = node.open;
      heading.setAttribute("aria-expanded", String(node.open));
      this.saveFolders(this.folders);
    };
    const group = document.createElement("div");
    group.setAttribute("role", "group");
    group.append(...content);
    node.append(heading, group);
    return node;
  }

  get selectedItem() {
    return this.items.get(this.selectedKey) ?? this.root;
  }

  get selectedFolder() {
    const item = this.selectedItem;
    return item.children ? item : documentFolder(this.root, item.id);
  }

  select(key, focus = false) {
    this.selectedKey = key;
    this.renderSelection();
    if (focus) [...this.tree.querySelectorAll("[data-selection-key]")]
      .find(node => node.dataset.selectionKey === key)?.focus();
  }

  selectRoot() {
    this.select("workspace");
  }

  renderSelection() {
    const item = this.selectedItem;
    for (const node of this.tree.querySelectorAll("[data-selection-key]"))
      node.setAttribute("aria-selected", String(node.dataset.selectionKey === item.key));
    this.selectionChanged(item);
  }

  selectDocument(id) {
    this.selectedKey = id ?? "workspace";
  }

  // Reveal ancestors for explicit source jumps; tab switches keep their state.
  reveal(workspace, doc) {
    const root = workspaceTree(workspace), target = documentNode(root, doc.id);
    if (!target) return;
    this.revealPath(root, target.path);
  }

  revealPath(root, path) {
    for (const item of treeFolders(root))
      if (!item.path || path.startsWith(item.path + "/")) this.folders[item.key] = true;
    this.saveFolders(this.folders);
  }

  render(workspace) {
    this.root = workspaceTree(workspace);
    this.items = new Map([[this.root.key, this.root]]);
    this.selectedKey ??= workspace.active ?? "workspace";
    const build = item => {
      this.items.set(item.key, item);
      if (item.children) return this.folder(item, item.children.map(build));
      const doc = workspace.documents[item.id];
      const button = document.createElement("button");
      button.className = "explorer-file";
      button.classList.toggle("module-file", doc.filename.split("/").at(-1) === "ccgo.mod");
      button.textContent = item.label;
      button.setAttribute("aria-label", item.label);
      button.dataset.documentId = doc.id;
      button.dataset.treePath = item.path;
      button.dataset.selectionKey = item.key;
      const indicator = document.createElement("span");
      indicator.className = "example-modified-indicator";
      indicator.title = "Differs from the current original";
      indicator.setAttribute("aria-hidden", "true");
      button.prepend(indicator);
      button.title = doc.filename;
      button.setAttribute("role", "treeitem");
      button.onfocus = () => this.select(item.key);
      button.onclick = () => this.open(doc.id);
      return button;
    };
    const projectLabels = new Map(treeFolders(this.root)
      .filter(node => node.projectId && !node.prefix).map(node => [node.projectId, node.label]));
    this.tree.replaceChildren(...this.root.children.map(build));
    this.renderSelection();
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
