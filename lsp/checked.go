package lsp

import (
	"slices"
	"strings"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/typecheck"
)

// checkedRanges returns disjoint verified regions, including closed subterms
// inside incomplete definitions. The cache belongs to this source revision.
func (d *document) checkedRanges() []Range {
	if d.checked != nil {
		return d.checked
	}
	var candidates, blocked []parser.Span
	if span := d.result.File.PackageSpan; span.Start.Offset < span.End.Offset {
		candidates = append(candidates, span)
	}
	for _, info := range d.result.Infos {
		if !info.ScopeOnly && info.Status == typecheck.Checked && info.Span.Start.Offset < info.Span.End.Offset {
			candidates = append(candidates, info.Span)
		}
	}
	for _, comment := range d.result.File.Comments {
		candidates = append(candidates, comment.Range())
	}
	for _, diagnostic := range d.result.Diagnostics {
		if diagnostic.Span.Start.Filename == d.filename || diagnostic.Span.Start.Filename == d.uri {
			span := diagnostic.Span
			if span.Start.Offset == span.End.Offset {
				span.Start.Offset = max(0, span.Start.Offset-1)
				span.End.Offset = min(len(d.text), span.End.Offset+1)
			}
			blocked = append(blocked, span)
		}
	}
	for _, goal := range d.result.Goals {
		blocked = append(blocked, goal.Span)
	}
	order := func(a, b parser.Span) int {
		if a.Start.Offset != b.Start.Offset {
			return a.Start.Offset - b.Start.Offset
		}
		return b.End.Offset - a.End.Offset
	}
	slices.SortFunc(candidates, order)
	slices.SortFunc(blocked, order)

	// Reject recovered regions intersecting errors or goals, then merge successes.
	var merged []parser.Span
	block := 0
	lastBlockedEnd := 0
	for _, span := range candidates {
		for block < len(blocked) && blocked[block].End.Offset <= span.Start.Offset {
			lastBlockedEnd = max(lastBlockedEnd, blocked[block].End.Offset)
			block++
		}
		if block < len(blocked) && blocked[block].Start.Offset < span.End.Offset {
			continue
		}
		if len(merged) > 0 {
			last := &merged[len(merged)-1]
			joins := span.Start.Offset <= last.End.Offset
			if !joins && last.End.Offset >= lastBlockedEnd {
				joins = strings.Trim(d.text[last.End.Offset:span.Start.Offset], " \t,;") == ""
			}
			if joins {
				if span.End.Offset > last.End.Offset {
					last.End = span.End
				}
				continue
			}
		}
		merged = append(merged, span)
	}
	d.checked = make([]Range, 0, len(merged))
	for _, span := range merged {
		d.checked = append(d.checked, d.sourceRange(span))
	}
	d.checkedLines = d.closedLines(merged, blocked)
	return d.checked
}

// A whole line is complete when all its code is covered. Comments and empty
// lines are complete independently of any surrounding unfinished definition.
func (d *document) closedLines(regions, blocked []parser.Span) []int {
	lines := []int{}
	region, block := 0, 0
	for line, start := range d.lines {
		end := d.lineEnd(line)
		for region < len(regions) && regions[region].End.Offset <= start {
			region++
		}
		for block < len(blocked) && blocked[block].End.Offset <= start {
			block++
		}
		closed := block >= len(blocked) || blocked[block].Start.Offset >= end
		for offset := start; offset < end; {
			for region < len(regions) && regions[region].End.Offset <= offset {
				region++
			}
			switch {
			case region < len(regions) && regions[region].Start.Offset <= offset:
				offset = min(end, regions[region].End.Offset)
			case d.text[offset] == ' ' || d.text[offset] == '\t' || d.text[offset] == '\r' || d.text[offset] == ';' || d.text[offset] == ',':
				offset++
			default:
				closed = false
				offset = end
			}
		}
		if closed {
			lines = append(lines, line)
		}
	}
	return lines
}
