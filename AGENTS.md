# Monaco integration

- Use the published `monaco-editor` npm package without modifications.
- Do not fork Monaco, vendor a modified copy, patch its source or generated
  bundles, or edit `node_modules` to change editor behavior.
- Implement ccgo-specific UI and behavior in this repository using Monaco's
  public APIs and standard browser APIs. This includes the file explorer,
  editor tabs, navigation history, diagnostics and context panes.
- Keep Monaco upgrades as dependency updates; ccgo's editor integrations must
  remain separate from the upstream editor implementation.

# Documentation

- Keep `LANGUAGE.md` limited to the language definition: syntax, typing,
  computation and language limits.
- Document IDE behavior and controls in `IDE.md`, and implementation details
  and tool APIs in `IMPLEMENTATION.md`.
- Keep build and test commands in `README.md`.
- For visible UI fixes, embed a screenshot in the PR description showing the
  corrected case, including the relevant cursor or selection state.
