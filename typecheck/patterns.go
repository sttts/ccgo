package typecheck

import (
	"go/token"
	"strconv"

	"github.com/sttts/ccgo/parser"
)

type recursionContext struct {
	self       uint64
	parameters []uint64
	roots      map[uint64]*dataDefinition
	candidates map[uint64]bool
	used       bool
}

type patternBinding struct {
	pattern *parser.NamePattern
	value   judgment
}
type patternRow struct {
	patterns []parser.Pattern
	bindings []patternBinding
	clause   parser.Case
	used     *bool
}

func (c *checker) descends(t term, root uint64, env environment) bool {
	if !c.k.Step() {
		return false
	}
	switch t := c.k.Reduce(t).(type) {
	case variable:
		for entry := env.head; entry != nil; entry = entry.parent {
			if entry.symbol.ID == t.ID && entry.symbol.smaller[root] {
				return true
			}
		}
	case *application:
		return c.descends(t.Function, root, env)
	case *fieldProjection:
		return c.descends(t.Value, root, env)
	case *arrayProjection:
		return c.descends(t.Value, root, env)
	}
	return false
}

func (c *checker) ancestors(value term, env environment) map[uint64]bool {
	result := map[uint64]bool{}
	if c.recursive == nil {
		return result
	}
	for root := range c.recursive.roots {
		if c.descends(value, root, env) {
			result[root] = true
		}
	}
	if variable, ok := c.k.Reduce(value).(variable); ok {
		if c.recursive.roots[variable.ID] != nil {
			result[variable.ID] = true
		}
	}
	return result
}

func (c *checker) dataSwitch(node *parser.SwitchStmt, test judgment, expected term, env environment) judgment {
	if data, ok := c.k.Reduce(test.typ).(*dataType); ok && !data.Definition.Complete {
		c.error(node.Range(), "inductive-definition", "an inductive type cannot be eliminated before its declaration is complete")
		return bad()
	}
	if !c.k.CanEliminate(test.typ, expected) {
		c.error(node.Range(), "prop-elimination", "this proposition can only be eliminated into Prop")
		return bad()
	}
	if _, sum := c.k.Reduce(test.typ).(*dataType); !sum {
		if _, record := c.k.Reduce(test.typ).(*recordType); !record {
			if test.status == Checked {
				c.error(node.Value.Range(), "pattern-type", "switch requires a sum, record or boolean value")
				return bad()
			}
			return judgment{value: unknown{}, typ: expected, status: test.status}
		}
	}
	rows := []patternRow{}
	used := []*bool{}
	for _, clause := range node.Cases {
		flag := new(bool)
		used = append(used, flag)
		patterns := clause.Patterns
		if len(patterns) == 0 {
			patterns = []parser.Pattern{&parser.Wildcard{Span: clause.Range()}}
		}
		for _, pattern := range patterns {
			rows = append(rows, patternRow{patterns: []parser.Pattern{pattern}, clause: clause, used: flag})
		}
	}
	inner := env
	inner.frame = c.fresh()
	value := c.patternMatrix([]judgment{test}, rows, expected, inner, nil, node.Range())
	value.status = combine(value.status, test.status)
	for i, flag := range used {
		if !*flag {
			c.error(node.Cases[i].Range(), "unreachable-pattern", "this case is impossible or already covered")
			value.status = Invalid
		}
	}
	return value
}

func (c *checker) simplePattern(pattern parser.Pattern, value judgment, env environment) (parser.Pattern, *patternBinding) {
	if pattern == nil {
		return &parser.Wildcard{}, nil
	}
	if name, ok := pattern.(*parser.NamePattern); ok {
		if binding := env.lookup(name.Name); binding != nil && binding.status == Checked {
			if constant, ok := c.constantPattern(c.k.Reduce(binding.value), name.Range()); ok {
				return constant, nil
			}
		}
		return &parser.Wildcard{Span: name.Range()}, &patternBinding{pattern: name, value: value}
	}
	return pattern, nil
}

func (c *checker) constantPattern(value term, span parser.Span) (parser.Pattern, bool) {
	switch value := value.(type) {
	case literal:
		if value.Type == "bool" {
			return &parser.LiteralPattern{Span: span, Value: &parser.Ident{Span: span, Name: value.Text}}, true
		}
		kind, text := token.INT, value.Text
		if value.Type == "string" {
			kind, text = token.STRING, strconv.Quote(text)
		}
		return &parser.LiteralPattern{Span: span, Value: &parser.Literal{Span: span, Kind: kind, Text: text}}, true
	case *constructorValue:
		payload, ok := c.constantPattern(c.k.Reduce(value.Payload), span)
		if !ok {
			return nil, false
		}
		return &parser.ConstructorPattern{Span: span, Elements: []parser.PatternElement{{Span: span, Key: &parser.Ident{Span: span, Name: value.Type.Definition.Constructors[value.Constructor].Name}, Value: payload}}}, true
	case *recordValue:
		record, ok := c.k.Reduce(value.Type).(*recordType)
		if !ok {
			return nil, false
		}
		pattern := &parser.ConstructorPattern{Span: span}
		for i, field := range value.Fields {
			child, ok := c.constantPattern(c.k.Reduce(field), span)
			if !ok {
				return nil, false
			}
			pattern.Elements = append(pattern.Elements, parser.PatternElement{Span: span, Key: &parser.Ident{Span: span, Name: record.Fields[i].Name}, Value: child})
		}
		return pattern, true
	}
	return nil, false
}

func wild(pattern parser.Pattern) bool { _, ok := pattern.(*parser.Wildcard); return ok }

func (c *checker) patternMatrix(values []judgment, rows []patternRow, expected term, env environment, replacements map[uint64]term, span parser.Span) judgment {
	if !c.k.Step() {
		return bad()
	}
	for _, value := range values {
		if data, ok := c.k.Reduce(value.typ).(*dataType); ok && len(data.Definition.Constructors) == 0 {
			return judgment{value: &matchValue{Test: value.value, Type: expected}, typ: expected, status: Checked}
		}
	}
	if len(rows) == 0 {
		for _, value := range values {
			if data, ok := c.k.Reduce(value.typ).(*dataType); ok {
				possible := false
				for i := range data.Definition.Constructors {
					_, indices := c.k.ConstructorType(data, i)
					active := map[uint64]term{}
					compatible := true
					for j, index := range data.Args[len(data.Definition.Params):] {
						if !c.k.BranchEquation(index, indices[j], active) {
							compatible = false
							break
						}
					}
					possible = possible || compatible
				}
				if !possible {
					return judgment{value: &matchValue{Test: value.value, Arms: make([]matchArm, len(data.Definition.Constructors)), Type: expected}, typ: expected, status: value.status}
				}
			}
		}
		c.error(span, "non-exhaustive", "constructor patterns do not cover every possible value")
		return bad()
	}
	column := -1
	for i := range values {
		for r := range rows {
			pattern, binding := c.simplePattern(rows[r].patterns[i], values[i], env)
			rows[r].patterns = append([]parser.Pattern{}, rows[r].patterns...)
			rows[r].patterns[i] = pattern
			if binding != nil {
				rows[r].bindings = append(append([]patternBinding{}, rows[r].bindings...), *binding)
			}
			if !wild(pattern) && column < 0 {
				column = i
			}
		}
	}
	if column < 0 {
		row := rows[0]
		*row.used = true
		for _, binding := range row.bindings {
			value := c.k.Substitute(binding.value.value, replacements)
			typ := c.k.Substitute(binding.value.typ, replacements)
			variable, ok := value.(variable)
			if !ok {
				variable = parameter{ID: c.fresh(), Type: typ}
			}
			variable.Name, variable.Type = binding.pattern.Name, typ
			if env.current(variable.Name) {
				c.error(binding.pattern.Range(), "duplicate-pattern-name", "duplicate pattern variable "+variable.Name)
				return bad()
			}
			smaller := map[uint64]bool{}
			if c.recursive != nil {
				for root := range c.recursive.roots {
					if c.descends(value, root, env) {
						smaller[root] = true
					}
				}
			}
			env = env.add(&symbol{variable: variable, value: value, status: binding.value.status, typeState: Checked, frame: env.frame, span: binding.pattern.Range(), smaller: smaller})
			c.info(binding.pattern, typ, binding.value.status, env)
		}
		return c.block(&parser.Block{Span: row.clause.Range(), Statements: row.clause.Statements}, expected, env)
	}
	value := values[column]
	if !c.k.CanEliminate(value.typ, expected) {
		c.error(span, "prop-elimination", "a nested propositional pattern cannot expose computational fields")
		return bad()
	}
	switch shape := c.k.Reduce(value.typ).(type) {
	case *recordType:
		fresh, _ := c.k.SubstituteRecord(shape, nil)
		children := make([]judgment, len(fresh.Fields))
		fields := make([]term, len(fresh.Fields))
		inner := env
		for i, field := range fresh.Fields {
			children[i] = judgment{value: field, typ: field.Type, status: value.status}
			fields[i] = field
			hidden := field
			hidden.Name = ""
			inner = inner.add(&symbol{variable: hidden, value: field, status: value.status, typeState: Checked, frame: inner.frame})
		}
		active := map[uint64]term{}
		for id, replacement := range replacements {
			active[id] = replacement
		}
		if variable, ok := value.value.(variable); ok {
			active[variable.ID] = &recordValue{Type: fresh, Fields: fields}
			inner = c.refine(inner, variable.ID, active[variable.ID])
		}
		for i := range rows {
			patterns, valid := c.recordPatterns(rows[i].patterns[column], shape, env)
			if !valid {
				return bad()
			}
			rows[i].patterns = replacePatterns(rows[i].patterns, column, patterns)
		}
		body := c.patternMatrix(replaceValues(values, column, children), rows, c.k.Substitute(expected, active), inner, active, span)
		return judgment{value: &matchValue{Test: value.value, Arms: []matchArm{{Params: fresh.Fields, Body: body.value}}, Type: expected}, typ: expected, status: body.status}
	case *dataType:
		arms := make([]matchArm, len(shape.Definition.Constructors))
		state := value.status
		for index, constructor := range shape.Definition.Constructors {
			payload, resultIndices := c.k.ConstructorType(shape, index)
			params, payloadValue := c.k.PayloadParameters(payload)
			inner := env
			ancestry := c.ancestors(value.value, env)
			for _, param := range params {
				smaller := map[uint64]bool{}
				for root := range ancestry {
					if c.k.OccursData(param.Type, c.recursive.roots[root]) {
						smaller[root] = true
					}
				}
				hidden := param
				hidden.Name = ""
				inner = inner.add(&symbol{variable: hidden, value: param, status: value.status, typeState: Checked, frame: inner.frame, smaller: smaller})
			}
			active := map[uint64]term{}
			for id, t := range replacements {
				active[id] = t
			}
			possible := true
			for i, actual := range shape.Args[len(shape.Definition.Params):] {
				if !c.k.BranchEquation(actual, resultIndices[i], active) {
					possible = false
					break
				}
			}
			if !possible {
				continue
			}
			constructedType := &dataType{Definition: shape.Definition, Args: append(append([]term{}, shape.Args[:len(shape.Definition.Params)]...), resultIndices...)}
			constructed := &constructorValue{Type: constructedType, Constructor: index, Payload: payloadValue}
			if variable, ok := value.value.(variable); ok {
				active[variable.ID] = constructed
			}
			for range len(active) {
				for id, replacement := range active {
					active[id] = c.k.Substitute(replacement, active)
				}
			}
			for id, replacement := range active {
				inner = c.refine(inner, id, replacement)
			}
			branchType := c.k.Substitute(expected, active)
			children := []judgment{}
			for _, param := range params {
				children = append(children, judgment{value: c.k.Substitute(param, active), typ: c.k.Substitute(param.Type, active), status: value.status})
			}
			var selected []patternRow
			for _, row := range rows {
				pattern := row.patterns[column]
				var child parser.Pattern = &parser.Wildcard{Span: pattern.Range()}
				if !wild(pattern) {
					constructorPattern, ok := pattern.(*parser.ConstructorPattern)
					if !ok || len(constructorPattern.Elements) != 1 {
						c.error(pattern.Range(), "constructor-pattern", "sum patterns must select one constructor")
						state = Invalid
						continue
					}
					key, ok := constructorPattern.Elements[0].Key.(*parser.Ident)
					if !ok {
						c.error(pattern.Range(), "constructor-pattern", "expected a constructor name")
						state = Invalid
						continue
					}
					known := false
					for _, candidate := range shape.Definition.Constructors {
						if key.Name == candidate.Name {
							known = true
						}
					}
					if !known {
						c.error(key.Range(), "constructor-name", "unknown constructor "+key.Name)
						state = Invalid
						continue
					}
					if key.Name != constructor.Name {
						continue
					}
					if constructorPattern.Type != nil {
						annotation := c.typeExpression(constructorPattern.Type, inner)
						if !c.k.Equal(annotation.value, c.k.Substitute(shape, active)) {
							c.error(pattern.Range(), "pattern-type", "constructor pattern has a different type")
							state = Invalid
						}
					}
					child = constructorPattern.Elements[0].Value
				}
				pattern, binding := c.simplePattern(child, judgment{value: payloadValue, typ: payload, status: value.status}, inner)
				if binding != nil {
					row.bindings = append(append([]patternBinding{}, row.bindings...), *binding)
				}
				var patterns []parser.Pattern
				if record, ok := payload.(*recordType); ok && c.k.CanEliminate(record, universe(1)) {
					var valid bool
					patterns, valid = c.recordPatterns(pattern, record, inner)
					if !valid {
						state = Invalid
						continue
					}
				} else {
					patterns = []parser.Pattern{pattern}
				}
				row.patterns = replacePatterns(row.patterns, column, patterns)
				selected = append(selected, row)
			}
			body := c.patternMatrix(replaceValues(values, column, children), selected, branchType, inner, active, span)
			arms[index] = matchArm{Params: params, Body: body.value}
			state = combine(state, body.status)
		}
		return judgment{value: &matchValue{Test: value.value, Arms: arms, Type: expected}, typ: expected, status: state}
	default:
		return c.literalMatrix(values, rows, column, expected, env, replacements, span)
	}
}

func replacePatterns(patterns []parser.Pattern, column int, replacement []parser.Pattern) []parser.Pattern {
	result := append([]parser.Pattern{}, patterns[:column]...)
	result = append(result, replacement...)
	return append(result, patterns[column+1:]...)
}
func replaceValues(values []judgment, column int, replacement []judgment) []judgment {
	result := append([]judgment{}, values[:column]...)
	result = append(result, replacement...)
	return append(result, values[column+1:]...)
}

func (c *checker) recordPatterns(pattern parser.Pattern, shape *recordType, env environment) ([]parser.Pattern, bool) {
	result := make([]parser.Pattern, len(shape.Fields))
	for i := range result {
		result[i] = &parser.Wildcard{Span: pattern.Range()}
	}
	if wild(pattern) {
		return result, true
	}
	record, ok := pattern.(*parser.ConstructorPattern)
	if !ok {
		c.error(pattern.Range(), "record-pattern", "expected a record pattern")
		return nil, false
	}
	if record.Type != nil {
		annotation := c.typeExpression(record.Type, env)
		if !c.k.Equal(annotation.value, shape) {
			c.error(record.Range(), "pattern-type", "record pattern has a different type")
			return nil, false
		}
	}
	seen := map[int]bool{}
	for i, element := range record.Elements {
		index := i
		if element.Key != nil {
			name, ok := element.Key.(*parser.Ident)
			if !ok {
				c.error(element.Range(), "field-name", "expected a record field name")
				return nil, false
			}
			index = fieldIndex(shape, name.Name)
		}
		if index < 0 || index >= len(result) || seen[index] {
			c.error(element.Range(), "record-pattern", "unknown or duplicate record pattern field")
			return nil, false
		}
		seen[index] = true
		result[index] = element.Value
	}
	return result, true
}

func (c *checker) literalMatrix(values []judgment, rows []patternRow, column int, expected term, env environment, replacements map[uint64]term, span parser.Span) judgment {
	value := values[column]
	var literalValue term
	for _, row := range rows {
		if pattern, ok := row.patterns[column].(*parser.LiteralPattern); ok {
			literalValue = c.check(pattern.Value, value.typ, env).value
			break
		}
		if name, ok := row.patterns[column].(*parser.NamePattern); ok {
			if binding := env.lookup(name.Name); binding != nil {
				literalValue = binding.value
				break
			}
		}
	}
	if literalValue == nil {
		c.error(span, "pattern-type", "unsupported literal pattern")
		return bad()
	}
	var yes, no []patternRow
	for _, row := range rows {
		pattern := row.patterns[column]
		if wild(pattern) {
			yes = append(yes, row)
			no = append(no, row)
			continue
		}
		var candidate term
		if p, ok := pattern.(*parser.LiteralPattern); ok {
			candidate = c.check(p.Value, value.typ, env).value
		} else if p, ok := pattern.(*parser.NamePattern); ok {
			if binding := env.lookup(p.Name); binding != nil {
				candidate = binding.value
			}
		}
		if candidate != nil && c.k.Equal(candidate, literalValue) {
			row.patterns = replacePatterns(row.patterns, column, []parser.Pattern{&parser.Wildcard{Span: pattern.Range()}})
			yes = append(yes, row)
		} else {
			no = append(no, row)
		}
	}
	active := map[uint64]term{}
	for id, t := range replacements {
		active[id] = t
	}
	inner := env
	if variable, ok := value.value.(variable); ok {
		active[variable.ID] = literalValue
		inner = c.refine(inner, variable.ID, literalValue)
	}
	left := c.patternMatrix(values, yes, c.k.Substitute(expected, active), inner, active, span)
	var right judgment
	if boolean, ok := c.k.Reduce(literalValue).(literal); ok && boolean.Type == "bool" {
		other := literal{Type: "bool", Text: "false"}
		if boolean.Text == "false" {
			other.Text = "true"
		}
		for i := range no {
			p := no[i].patterns[column]
			if !wild(p) {
				no[i].patterns = replacePatterns(no[i].patterns, column, []parser.Pattern{&parser.Wildcard{Span: p.Range()}})
			}
		}
		active = map[uint64]term{}
		for id, t := range replacements {
			active[id] = t
		}
		inner = env
		if variable, ok := value.value.(variable); ok {
			active[variable.ID] = other
			inner = c.refine(inner, variable.ID, other)
		}
		right = c.patternMatrix(values, no, c.k.Substitute(expected, active), inner, active, span)
	} else {
		right = c.patternMatrix(values, no, expected, env, replacements, span)
	}
	test := &operation{Op: token.EQL, Args: []term{value.value, literalValue}, Type: primitive("bool")}
	return judgment{value: &choice{Test: test, Yes: left.value, No: right.value, Type: expected}, typ: expected, status: combine(left.status, right.status)}
}
