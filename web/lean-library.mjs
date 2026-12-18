// Resolve a versioned library catalog before fetching any compiled module.
export function leanLibraryPlan(manifest, imports, available = () => false) {
  const result = [], visited = new Set(), visiting = new Set();
  const visit = name => {
    if (visited.has(name)) return;
    const module = manifest.modules[name];
    if (!module) {
      if (available(name)) return;
      throw new Error(`The pinned Lean library does not contain ${name}.`);
    }
    if (visiting.has(name)) throw new Error(`Cyclic library import: ${name}`);
    visiting.add(name);
    for (const imported of module.imports) visit(imported);
    visiting.delete(name);
    visited.add(name);
    if (!module.core && !available(name)) result.push({ name, ...module });
  };
  for (const name of imports) visit(name);
  return result;
}

export class LeanLibrary {
  constructor({ base, leanCommit, mathlibCommit, fetchBytes, writeFile, available, progress, discard }) {
    Object.assign(this, { base, leanCommit, mathlibCommit, fetchBytes, writeFile, available, progress, discard });
    this.loaded = new Set();
  }

  async load(imports) {
    const available = name => this.loaded.has(name) || this.available(name);
    if (!imports.length) return;
    if (!this.manifest) {
      const bytes = await this.fetchBytes(this.base + "manifest.json");
      const manifest = JSON.parse(new TextDecoder().decode(bytes));
      if (manifest.format !== 1 || manifest.leanCommit !== this.leanCommit || manifest.mathlibCommit !== this.mathlibCommit || typeof manifest.fullMathlib !== "boolean")
        throw new Error("Lean's Mathlib catalog does not match this compiler. Reload the IDE to get matching assets.");
      this.manifest = manifest;
    }
    const plan = leanLibraryPlan(this.manifest, imports, available);
    if (!plan.length) return;
    let completed = 0, next = 0;
    const total = plan.reduce((sum, module) => sum + module.compressedBytes, 0);
    const progress = () => this.progress(`Loading Lean imports: ${completed}/${plan.length} modules (${Math.ceil(total / 1024 / 1024)} MiB)…`);
    progress();

    // Bound network requests and decompression buffers, even for large closures.
    let failure;
    await Promise.all(Array.from({ length: Math.min(8, plan.length) }, async () => {
      while (!failure && next < plan.length) {
        const module = plan[next++];
        try {
          await this.install(module);
          this.loaded.add(module.name);
          completed++;
          if (completed % 16 === 0 || completed === plan.length) progress();
        } catch (error) { failure ??= error; }
      }
    }));
    if (failure) throw failure;
  }

  async install(module) {
    if (!/^[0-9a-f]{64}$/.test(module.sha256) || module.file !== module.sha256 + ".pack")
      throw new Error(`Invalid artifact identity for Lean module ${module.name}.`);
    const compressed = await this.fetchBytes(this.base + module.file);
    const hash = [...new Uint8Array(await crypto.subtle.digest("SHA-256", compressed))].map(byte => byte.toString(16).padStart(2, "0")).join("");
    if (hash !== module.sha256) {
      await this.discard?.(this.base + module.file);
      throw new Error(`Checksum mismatch loading Lean module ${module.name}. Retry to download it again.`);
    }
    const bytes = new Uint8Array(await new Response(new Blob([compressed]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());
    if (bytes.length !== module.bytes) throw new Error(`Invalid artifact size for Lean module ${module.name}.`);
    for (const file of module.files) {
      if (!/^[\p{L}\p{N}_'.\/-]+\.(?:olean|ir|ir\.sig)$/u.test(file.path) || file.path.startsWith("/") || file.path.split("/").includes("..")
        || file.offset < 0 || file.bytes < 0 || file.offset + file.bytes > bytes.length)
        throw new Error(`Invalid artifact path or range for Lean module ${module.name}.`);
      this.writeFile(file.path, bytes.subarray(file.offset, file.offset + file.bytes));
    }
  }
}
export const leanAssetVersion = (runtime, libraryID) => libraryID ? `${runtime}-${libraryID.slice(0, 12)}` : runtime;
