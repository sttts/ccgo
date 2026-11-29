export class Navigation {
  constructor(current, restore, changed) {
    this.restore = restore;
    this.current = current;
    this.changed = changed;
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
    this.write(false);
    window.addEventListener("popstate", (event) => {
      if (event.state?.ccgo?.session !== this.session) return;
      this.entries[this.index] = this.current();
      this.index = event.state.ccgo.index;
      const target = this.entries[this.index];
      this.restore(target);
      this.entries[this.index] = this.current();
      this.write(false);
    });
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
    const fragment = location.id
      ? `#file=${encodeURIComponent(location.id)}`
      : "#";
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
