package lsp

import (
	"slices"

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
		if info.Status == typecheck.Checked && info.Span.Start.Offset < info.Span.End.Offset {
			candidates = append(candidates, info.Span)
		}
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
	for _, span := range candidates {
		for block < len(blocked) && blocked[block].End.Offset <= span.Start.Offset {
			block++
		}
		if block < len(blocked) && blocked[block].Start.Offset < span.End.Offset {
			continue
		}
		if len(merged) > 0 && span.Start.Offset <= merged[len(merged)-1].End.Offset {
			last := &merged[len(merged)-1]
			if span.End.Offset > last.End.Offset {
				last.End = span.End
			}
		} else {
			merged = append(merged, span)
		}
	}
	d.checked = make([]Range, 0, len(merged))
	for _, span := range merged {
		d.checked = append(d.checked, d.sourceRange(span))
	}
	d.checkedLines = d.closedLines(merged, blocked)
	return d.checked
}

// A whole line is verified when all its code is covered. Comments, whitespace
// and statement separators do not turn a completed line into a partial one.
func (d *document) closedLines(regions, blocked []parser.Span) []int {
	lines := []int{}
	region, comment, block := 0, 0, 0
	comments := d.result.File.Comments
	for line, start := range d.lines {
		end := d.lineEnd(line)
		for region < len(regions) && regions[region].End.Offset <= start {
			region++
		}
		hasTerm := region < len(regions) && regions[region].Start.Offset <= start && regions[region].End.Offset > start
		for block < len(blocked) && blocked[block].End.Offset <= start {
			block++
		}
		closed := block >= len(blocked) || blocked[block].Start.Offset >= end
		for offset := start; offset < end; {
			for region < len(regions) && regions[region].End.Offset <= offset {
				region++
			}
			for comment < len(comments) && comments[comment].End.Offset <= offset {
				comment++
			}
			switch {
			case region < len(regions) && regions[region].Start.Offset <= offset:
				hasTerm = true
				offset = min(end, regions[region].End.Offset)
			case comment < len(comments) && comments[comment].Start.Offset <= offset:
				offset = min(end, comments[comment].End.Offset)
			case d.text[offset] == ' ' || d.text[offset] == '\t' || d.text[offset] == '\r' || d.text[offset] == ';':
				offset++
			default:
				closed = false
				offset = end
			}
		}
		if closed && hasTerm {
			lines = append(lines, line)
		}
	}
	return lines
}
