# Monaco integration

- Use the published `monaco-editor` npm package without modifications.
- Do not fork Monaco, vendor a modified copy, patch its source or generated
  bundles, or edit `node_modules` to change editor behavior.
- Implement ccgo-specific UI and behavior in this repository using Monaco's
  public APIs and standard browser APIs. This includes the file explorer,
  editor tabs, navigation history, diagnostics and context panes.
- Keep Monaco upgrades as dependency updates; ccgo's editor integrations must
  remain separate from the upstream editor implementation.
