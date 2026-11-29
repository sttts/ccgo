package lsp

import "strconv"

func (d *document) contextGroups(offset int) []ContextGroup {
	groups := []ContextGroup{
		{ID: "local", Kind: "local", Label: "Local", Available: true, Message: "No local bindings at this position."},
		{ID: "axioms", Kind: "axioms", Label: "Axioms", Available: true, Message: "No axioms are declared. Function parameters and local assumptions appear under Local."},
		{ID: "file", Kind: "file", Label: "Current File", Available: true, Message: "No earlier declarations from this file are visible here."},
		{ID: "package", Kind: "package", Label: "Package", Available: true, Message: "No declarations from other package files are visible here."},
	}
	visible := d.context(offset)
	for _, binding := range visible {
		if binding.Imported {
			continue
		}
		index := 2
		if binding.Local {
			index = 0
		} else if binding.Span.Start.Filename != d.filename {
			index = 3
		}
		groups[index].Bindings = append(groups[index].Bindings, d.binding(binding))
	}
	seen := map[string]int{}
	for _, imported := range d.result.Imports {
		id := "import:" + imported.Path + ":" + imported.Name
		seen[id]++
		if seen[id] > 1 {
			id += ":" + strconv.Itoa(seen[id])
		}
		label := imported.Path
		if imported.Name != "" && imported.Name != "." && imported.Name != "_" {
			label = imported.Name + " · " + label
		}
		group := ContextGroup{ID: id, Kind: "import", Label: label, Status: string(imported.Status), Available: imported.Span.End.Offset <= offset}
		for _, file := range imported.Files {
			group.Files = append(group.Files, d.location(file))
		}
		if group.Available {
			members := imported.Bindings
			if imported.Name == "." {
				members = nil
				for _, binding := range visible {
					if binding.Imported && binding.ImportPath == imported.Path {
						members = append(members, binding)
					}
				}
			} else if imported.Name != "_" {
				group.Available = false
				for _, binding := range visible {
					if binding.Imported && binding.ImportPath == imported.Path && binding.Name == imported.Name {
						group.Available = true
						break
					}
				}
			}
			if group.Available {
				group.Bindings = d.bindings(members)
			}
		}
		switch {
		case !group.Available:
			group.Message = "Import bindings are not in scope at this position."
		case imported.Name == "_":
			group.Message = "Blank import: no names are introduced."
		case imported.Path == "ccgo/goccgo":
			group.Message = "Statically linked GoCCGo binding intrinsics; no source download is required."
		case len(imported.Files) == 0:
			group.Message = "Package source is not loaded. See Problems to resolve this import."
		default:
			group.Message = "No exported bindings are available."
		}
		groups = append(groups, group)
	}
	for i := range groups {
		if groups[i].Bindings == nil {
			groups[i].Bindings = []Binding{}
		}
		if groups[i].Files == nil {
			groups[i].Files = []Location{}
		}
	}
	return groups
}
