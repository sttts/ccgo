import { sourceName } from "./projects.mjs";

export class ContextView {
  constructor(root, navigate, state, save) {
    this.root = root;
    this.navigate = navigate;
    this.state = state;
    this.save = save;
    this.nodes = new Map();
  }

  render(uri, groups) {
    const sections = groups.map((group) => {
      const key = `${uri}\n${group.id}`;
      let entry = this.nodes.get(key);
      if (!entry) {
        const node = document.createElement(
          group.kind === "local" ? "section" : "details",
        );
        node.className = "context-group";
        node.dataset.contextGroup = group.id;
        node.dataset.contextKind = group.kind;
        const heading = document.createElement(
          group.kind === "local" ? "div" : "summary",
        );
        heading.className = "context-group-heading";
        const label = document.createElement("span");
        label.className = "context-group-label";
        const status = document.createElement("small");
        status.className = "context-group-status";
        const count = document.createElement("span");
        count.className = "count";
        const content = document.createElement("div");
        content.className = "context-group-content";
        heading.append(label, status, count);
        node.append(heading, content);
        if (group.kind !== "local") {
          node.open = this.state[uri]?.[group.id] ?? false;
          node.ontoggle = () => {
            if (!node.isConnected) return;
            this.state[uri] ??= {};
            this.state[uri][group.id] = node.open;
            this.save(this.state);
          };
        }
        entry = { node, label, status, count, content };
        this.nodes.set(key, entry);
      }
      const signature = JSON.stringify(group);
      if (entry.signature !== signature) {
        entry.signature = signature;
        entry.label.textContent = group.label;
        entry.label.title = group.label;
        entry.count.textContent = group.bindings.length;
        entry.status.textContent = group.status ?? "";
        entry.status.dataset.status = group.status ?? "";
        entry.content.replaceChildren();
        for (const file of group.files) {
          const button = document.createElement("button");
          button.className = "context-file";
          button.textContent = `Open ${sourceName(file.uri)}`;
          button.onclick = () => this.navigate(file);
          entry.content.append(button);
        }
        for (const binding of group.bindings)
          entry.content.append(this.binding(binding));
        if (!group.bindings.length) {
          const message = document.createElement("p");
          message.className = "empty-state";
          message.textContent = group.message;
          entry.content.append(message);
        }
      }
      return entry.node;
    });

    // Leave unchanged sections mounted, preserving focus, scroll and expansion.
    sections.forEach((node, index) => {
      const current = this.root.children[index];
      if (current !== node) this.root.insertBefore(node, current ?? null);
    });
    while (this.root.children.length > sections.length)
      this.root.lastElementChild.remove();
  }

  binding(binding) {
    const row = document.createElement("button");
    row.className = "context-binding";
    row.title = "Open definition";
    const name = document.createElement("span");
    name.className = "binding-name";
    name.textContent = binding.name;
    if (binding.status !== "checked") {
      const status = document.createElement("small");
      status.textContent = binding.status;
      name.append(status);
    }
    const type = document.createElement("span");
    type.className = "binding-type";
    type.textContent = binding.type;
    row.append(name, type);
    row.onclick = () =>
      this.navigate({ uri: binding.uri, range: binding.range });
    return row;
  }
}
