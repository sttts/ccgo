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
	if !c.k.step() {
		return false
	}
	switch t := c.k.reduce(t).(type) {
	case variable:
		for entry := env.head; entry != nil; entry = entry.parent {
			if entry.symbol.id == t.id && entry.symbol.smaller[root] {
				return true
			}
		}
	case *application:
		return c.descends(t.function, root, env)
	case *fieldProjection:
		return c.descends(t.value, root, env)
	case *arrayProjection:
		return c.descends(t.value, root, env)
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
	if variable, ok := c.k.reduce(value).(variable); ok {
		if c.recursive.roots[variable.id] != nil {
			result[variable.id] = true
		}
	}
	return result
}

func (c *checker) dataSwitch(node *parser.SwitchStmt, test judgment, expected term, env environment) judgment {
	if data, ok := c.k.reduce(test.typ).(*dataType); ok && !data.definition.complete {
		c.error(node.Range(), "inductive-definition", "an inductive type cannot be eliminated before its declaration is complete")
		return bad()
	}
	if !c.k.canEliminate(test.typ, expected) {
		c.error(node.Range(), "prop-elimination", "this proposition can only be eliminated into Prop")
		return bad()
	}
	if _, sum := c.k.reduce(test.typ).(*dataType); !sum {
		if _, record := c.k.reduce(test.typ).(*recordType); !record {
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
			if constant, ok := c.constantPattern(c.k.reduce(binding.value), name.Range()); ok {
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
		if value.typ == "bool" {
			return &parser.LiteralPattern{Span: span, Value: &parser.Ident{Span: span, Name: value.text}}, true
		}
		kind, text := token.INT, value.text
		if value.typ == "string" {
			kind, text = token.STRING, strconv.Quote(text)
		}
		return &parser.LiteralPattern{Span: span, Value: &parser.Literal{Span: span, Kind: kind, Text: text}}, true
	case *constructorValue:
		payload, ok := c.constantPattern(c.k.reduce(value.payload), span)
		if !ok {
			return nil, false
		}
		return &parser.ConstructorPattern{Span: span, Elements: []parser.PatternElement{{Span: span, Key: &parser.Ident{Span: span, Name: value.typ.definition.constructors[value.constructor].name}, Value: payload}}}, true
	case *recordValue:
		record, ok := c.k.reduce(value.typ).(*recordType)
		if !ok {
			return nil, false
		}
		pattern := &parser.ConstructorPattern{Span: span}
		for i, field := range value.fields {
			child, ok := c.constantPattern(c.k.reduce(field), span)
			if !ok {
				return nil, false
			}
			pattern.Elements = append(pattern.Elements, parser.PatternElement{Span: span, Key: &parser.Ident{Span: span, Name: record.fields[i].name}, Value: child})
		}
		return pattern, true
	}
	return nil, false
}

func wild(pattern parser.Pattern) bool { _, ok := pattern.(*parser.Wildcard); return ok }

func (c *checker) patternMatrix(values []judgment, rows []patternRow, expected term, env environment, replacements map[uint64]term, span parser.Span) judgment {
	if !c.k.step() {
		return bad()
	}
	for _, value := range values {
		if data, ok := c.k.reduce(value.typ).(*dataType); ok && len(data.definition.constructors) == 0 {
			return judgment{value: &matchValue{test: value.value, typ: expected}, typ: expected, status: Checked}
		}
	}
	if len(rows) == 0 {
		for _, value := range values {
			if data, ok := c.k.reduce(value.typ).(*dataType); ok {
				possible := false
				for i := range data.definition.constructors {
					_, indices := c.k.constructorType(data, i)
					active := map[uint64]term{}
					compatible := true
					for j, index := range data.args[len(data.definition.params):] {
						if !c.branchEquation(index, indices[j], active) {
							compatible = false
							break
						}
					}
					possible = possible || compatible
				}
				if !possible {
					return judgment{value: &matchValue{test: value.value, arms: make([]matchArm, len(data.definition.constructors)), typ: expected}, typ: expected, status: value.status}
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
			value := c.k.substitute(binding.value.value, replacements)
			typ := c.k.substitute(binding.value.typ, replacements)
			variable, ok := value.(variable)
			if !ok {
				variable = parameter{id: c.fresh(), typ: typ}
			}
			variable.name, variable.typ = binding.pattern.Name, typ
			if env.current(variable.name) {
				c.error(binding.pattern.Range(), "duplicate-pattern-name", "duplicate pattern variable "+variable.name)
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
	if !c.k.canEliminate(value.typ, expected) {
		c.error(span, "prop-elimination", "a nested propositional pattern cannot expose computational fields")
		return bad()
	}
	switch shape := c.k.reduce(value.typ).(type) {
	case *recordType:
		fresh, _ := c.k.substituteRecord(shape, nil)
		children := make([]judgment, len(fresh.fields))
		fields := make([]term, len(fresh.fields))
		inner := env
		for i, field := range fresh.fields {
			children[i] = judgment{value: field, typ: field.typ, status: value.status}
			fields[i] = field
			hidden := field
			hidden.name = ""
			inner = inner.add(&symbol{variable: hidden, value: field, status: value.status, typeState: Checked, frame: inner.frame})
		}
		active := map[uint64]term{}
		for id, replacement := range replacements {
			active[id] = replacement
		}
		if variable, ok := value.value.(variable); ok {
			active[variable.id] = &recordValue{typ: fresh, fields: fields}
			inner = c.refine(inner, variable.id, active[variable.id])
		}
		for i := range rows {
			patterns, valid := c.recordPatterns(rows[i].patterns[column], shape, env)
			if !valid {
				return bad()
			}
			rows[i].patterns = replacePatterns(rows[i].patterns, column, patterns)
		}
		body := c.patternMatrix(replaceValues(values, column, children), rows, c.k.substitute(expected, active), inner, active, span)
		return judgment{value: &matchValue{test: value.value, arms: []matchArm{{params: fresh.fields, body: body.value}}, typ: expected}, typ: expected, status: body.status}
	case *dataType:
		arms := make([]matchArm, len(shape.definition.constructors))
		state := value.status
		for index, constructor := range shape.definition.constructors {
			payload, resultIndices := c.k.constructorType(shape, index)
			params, payloadValue := c.payloadParameters(payload)
			inner := env
			ancestry := c.ancestors(value.value, env)
			for _, param := range params {
				smaller := map[uint64]bool{}
				for root := range ancestry {
					if c.occursData(param.typ, c.recursive.roots[root]) {
						smaller[root] = true
					}
				}
				hidden := param
				hidden.name = ""
				inner = inner.add(&symbol{variable: hidden, value: param, status: value.status, typeState: Checked, frame: inner.frame, smaller: smaller})
			}
			active := map[uint64]term{}
			for id, t := range replacements {
				active[id] = t
			}
			possible := true
			for i, actual := range shape.args[len(shape.definition.params):] {
				if !c.branchEquation(actual, resultIndices[i], active) {
					possible = false
					break
				}
			}
			if !possible {
				continue
			}
			constructedType := &dataType{definition: shape.definition, args: append(append([]term{}, shape.args[:len(shape.definition.params)]...), resultIndices...)}
			constructed := &constructorValue{typ: constructedType, constructor: index, payload: payloadValue}
			if variable, ok := value.value.(variable); ok {
				active[variable.id] = constructed
			}
			for range len(active) {
				for id, replacement := range active {
					active[id] = c.k.substitute(replacement, active)
				}
			}
			for id, replacement := range active {
				inner = c.refine(inner, id, replacement)
			}
			branchType := c.k.substitute(expected, active)
			children := []judgment{}
			for _, param := range params {
				children = append(children, judgment{value: c.k.substitute(param, active), typ: c.k.substitute(param.typ, active), status: value.status})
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
					for _, candidate := range shape.definition.constructors {
						if key.Name == candidate.name {
							known = true
						}
					}
					if !known {
						c.error(key.Range(), "constructor-name", "unknown constructor "+key.Name)
						state = Invalid
						continue
					}
					if key.Name != constructor.name {
						continue
					}
					if constructorPattern.Type != nil {
						annotation := c.typeExpression(constructorPattern.Type, inner)
						if !c.k.equal(annotation.value, c.k.substitute(shape, active)) {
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
				if record, ok := payload.(*recordType); ok && c.k.canEliminate(record, universe(1)) {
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
			arms[index] = matchArm{params: params, body: body.value}
			state = combine(state, body.status)
		}
		return judgment{value: &matchValue{test: value.value, arms: arms, typ: expected}, typ: expected, status: state}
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
	result := make([]parser.Pattern, len(shape.fields))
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
		if !c.k.equal(annotation.value, shape) {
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

// Only constructor disagreement proves impossibility; unknown neutral equations remain possible.
func (c *checker) branchEquation(left, right term, replacements map[uint64]term) bool {
	if !c.k.step() {
		return true
	}
	left, right = c.k.reduce(c.k.substitute(left, replacements)), c.k.reduce(c.k.substitute(right, replacements))
	wasRigid := c.k.rigid
	c.k.rigid = true
	equal := c.k.equal(left, right)
	c.k.rigid = wasRigid
	if equal {
		return true
	}
	if variable, ok := right.(variable); ok {
		if !c.termHasVariable(left, variable.id) {
			replacements[variable.id] = left
			return true
		}
	}
	if variable, ok := left.(variable); ok {
		if !c.termHasVariable(right, variable.id) {
			replacements[variable.id] = right
			return true
		}
	}
	if left, ok := left.(*constructorValue); ok {
		if right, ok := right.(*constructorValue); ok {
			if left.typ.definition != right.typ.definition || left.constructor != right.constructor {
				return false
			}
			return c.branchEquation(left.payload, right.payload, replacements)
		}
	}
	if left, ok := left.(*recordValue); ok {
		if right, ok := right.(*recordValue); ok && len(left.fields) == len(right.fields) {
			for i := range left.fields {
				if !c.branchEquation(left.fields[i], right.fields[i], replacements) {
					return false
				}
			}
			return true
		}
	}
	if left, ok := left.(literal); ok {
		if right, ok := right.(literal); ok {
			return left == right
		}
	}
	return true
}

func (c *checker) termHasVariable(t term, id uint64) bool {
	if !c.k.step() {
		return true
	}
	t = c.k.reduce(t)
	if variable, ok := t.(variable); ok && variable.id == id {
		return true
	}
	if _, open := t.(*meta); open {
		return true
	}
	for _, child := range termChildren(t) {
		if c.termHasVariable(child, id) {
			return true
		}
	}
	return false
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
		if candidate != nil && c.k.equal(candidate, literalValue) {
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
		active[variable.id] = literalValue
		inner = c.refine(inner, variable.id, literalValue)
	}
	left := c.patternMatrix(values, yes, c.k.substitute(expected, active), inner, active, span)
	var right judgment
	if boolean, ok := c.k.reduce(literalValue).(literal); ok && boolean.typ == "bool" {
		other := literal{typ: "bool", text: "false"}
		if boolean.text == "false" {
			other.text = "true"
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
			active[variable.id] = other
			inner = c.refine(inner, variable.id, other)
		}
		right = c.patternMatrix(values, no, c.k.substitute(expected, active), inner, active, span)
	} else {
		right = c.patternMatrix(values, no, expected, env, replacements, span)
	}
	test := &operation{op: token.EQL, args: []term{value.value, literalValue}, typ: primitive("bool")}
	return judgment{value: &choice{test: test, yes: left.value, no: right.value, typ: expected}, typ: expected, status: combine(left.status, right.status)}
}
