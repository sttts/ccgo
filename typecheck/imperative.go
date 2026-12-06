package typecheck

import (
	"go/token"
	"slices"

	"github.com/sttts/ccgo/core"
	"github.com/sttts/ccgo/parser"
)

type continuation func(environment, term) judgment

func (c *checker) block(node *parser.Block, expected term, env environment) judgment {
	previous, loop, breakTarget := c.continuation, c.loop, c.breakTarget
	c.continuation, c.loop, c.breakTarget = nil, nil, nil
	value := c.sequence(node.Statements, node.Range(), expected, env, nil)
	c.continuation, c.loop, c.breakTarget = previous, loop, breakTarget
	c.info(node, expected, value.status, env)
	return value
}
func (c *checker) branchBlock(node *parser.Block, expected term, env environment) judgment {
	value := c.sequence(node.Statements, node.Range(), expected, env, c.continuation)
	c.info(node, expected, value.status, env)
	return value
}
func (c *checker) sequence(statements []parser.Stmt, span parser.Span, expected term, env environment, next continuation) judgment {
	if len(statements) == 0 {
		c.result.Infos = append(c.result.Infos, Info{Span: span, Status: Checked, ScopeOnly: true, scope: env.head, typ: expected})
		if next != nil {
			return next(env, expected)
		}
		end := span
		end.Start = end.End
		if end.Start.Offset > 0 {
			end.Start.Offset--
			end.Start.Column--
		}
		c.error(end, "missing-return", "function body does not return a value")
		return bad()
	}
	statement, rest := statements[0], statements[1:]
	c.result.Infos = append(c.result.Infos, Info{Span: parser.Span{Start: span.Start, End: statement.Range().Start}, Status: Checked, ScopeOnly: true, scope: env.head, typ: expected})
	tailUsed := false
	tail := func(inner environment, typ term) judgment {
		tailUsed = true
		return c.sequence(rest, parser.Span{Start: statement.Range().End, End: span.End}, typ, inner, next)
	}
	var value judgment
	switch node := statement.(type) {
	case *parser.DeclStmt:
		inner, state := c.declaration(node.Decl, env)
		value = tail(inner, expected)
		value.status = combine(state, value.status)
		var bindings []*core.Let
		for entry := inner.head; entry != env.head && entry != nil; entry = entry.parent {
			if body := c.k.Definitions[entry.symbol.ID]; body != nil {
				bindings = append(bindings, &core.Let{Binding: entry.symbol.variable, Value: body})
			}
		}
		slices.Reverse(bindings)
		value.value = wrapLets(bindings, value.value)
	case *parser.AssignStmt:
		inner, bindings, state := c.assignment(node, env)
		value = tail(inner, expected)
		value.value = wrapLets(bindings, value.value)
		value.status = combine(state, value.status)
	case *parser.ExprStmt:
		expression := c.infer(node.Value, env)
		value = tail(env, expected)
		value.status = combine(expression.status, value.status)
	case *parser.OutputStmt:
		expression := c.output(node, env)
		value = tail(env, expected)
		value.status = combine(expression.status, value.status)
	case *parser.ReturnStmt:
		value = c.values(node.Values, expected, env)
		if len(rest) > 0 {
			checked := c.sequence(rest, span, expected, env, func(environment, term) judgment { return value })
			value.status = combine(value.status, checked.status)
		}
	case *parser.SwitchStmt, *parser.IfStmt, *parser.Block:
		var join continuation
		var binding *core.Let
		state := Checked
		if len(rest) > 0 || next != nil {
			binding, join, state = c.join(env, expected, tail)
		}
		previous, breakTarget := c.continuation, c.breakTarget
		c.continuation = join
		if _, ok := node.(*parser.SwitchStmt); ok {
			c.breakTarget = join
		}
		switch node := node.(type) {
		case *parser.SwitchStmt:
			value = c.switchStatement(node, expected, env)
		case *parser.IfStmt:
			value = c.ifStatement(node, expected, env)
		case *parser.Block:
			inner := env
			inner.frame = c.fresh()
			value = c.branchBlock(node, expected, inner)
		}
		c.continuation, c.breakTarget = previous, breakTarget
		if binding != nil {
			binding.Body = value.value
			value.value = binding
		}
		value.status = combine(value.status, state)
	case *parser.ForStmt:
		value = c.forStatement(node, expected, env, tail)
		if !tailUsed && len(rest) > 0 {
			later := c.sequence(rest, span, expected, env, func(environment, term) judgment { return judgment{value: unknown{}, typ: expected, status: Checked} })
			value.status = combine(value.status, later.status)
		}
	case *parser.BranchStmt:
		if node.Kind == token.BREAK && c.breakTarget != nil {
			value = c.breakTarget(env, expected)
		} else if c.loop == nil {
			c.error(node.Range(), "branch-context", "break and continue require an enclosing loop")
			value = bad()
		} else if node.Kind == token.BREAK {
			value = c.loop.exit(env, expected)
		} else {
			value = c.loop.again(env, expected)
		}
	default:
		c.error(node.Range(), "unsupported-statement", "this statement cannot be elaborated")
		value = tail(env, expected)
		value.status = Invalid
	}
	c.info(statement, expected, value.status, env)
	return value
}

// Output commands inspect a term without introducing a runtime effect or binding.
func (c *checker) output(node *parser.OutputStmt, env environment) judgment {
	value := c.infer(node.Value, env)
	c.info(node, value.typ, value.status, env)
	c.result.Infos[len(c.result.Infos)-1].value = value.value
	c.result.Outputs = append(c.result.Outputs, Output{Span: node.Range(), Command: node.Command, Name: node.Name, Status: value.status})
	return value
}
func wrapLets(bindings []*core.Let, body term) term {
	for i := len(bindings) - 1; i >= 0; i-- {
		bindings[i].Body = body
		body = bindings[i]
	}
	return body
}
func (c *checker) ifStatement(node *parser.IfStmt, expected term, env environment) judgment {
	no := []parser.Stmt{}
	if node.Else != nil {
		if block, ok := node.Else.(*parser.Block); ok {
			no = block.Statements
		} else {
			no = []parser.Stmt{node.Else}
		}
	}
	return c.switchStatement(&parser.SwitchStmt{Span: node.Range(), Value: node.Condition, Cases: []parser.Case{
		{Span: node.Then.Range(), Patterns: []parser.Pattern{&parser.NamePattern{Span: node.Condition.Range(), Name: "true"}}, Statements: node.Then.Statements},
		{Span: node.Range(), Patterns: []parser.Pattern{&parser.NamePattern{Span: node.Condition.Range(), Name: "false"}}, Statements: no},
	}}, expected, env)
}

// A branch passes all live mutable slots in one record to one shared tail.
func (c *checker) join(env environment, expected term, tail continuation) (*core.Let, continuation, Status) {
	slots := liveSlots(env)
	fields := make([]parameter, len(slots))
	kinds := make([]term, len(slots))
	for i, slot := range slots {
		fields[i] = parameter{ID: c.fresh(), Name: slot.Name, Type: slot.Type}
		kinds[i] = c.k.TypeOf(slot.Type)
	}
	stateType := &recordType{Fields: fields, Kind: c.k.MaximumSort(kinds, 1)}
	state := parameter{ID: c.fresh(), Name: "$state", Type: stateType}

	// Goal contexts retain this binder without showing it as a source variable.
	hidden := state
	hidden.Name = ""
	inner := env.add(&symbol{variable: hidden, value: hidden, status: Checked, typeState: Checked, frame: env.frame})
	for i, slot := range slots {
		updated := *slot
		updated.ID = c.fresh()
		updated.definition = nil
		updated.value = &fieldProjection{Value: state, Index: i, Type: slot.Type}
		inner = inner.add(&updated)
	}
	body := tail(inner, expected)
	signature := c.functionType([]parameter{state}, expected)
	binding := parameter{ID: c.fresh(), Name: "$next", Type: signature}
	lambda := &functionValue{Type: signature, Body: body.value}
	next := func(branch environment, typ term) judgment {
		values := make([]term, len(slots))
		status := Checked
		for i, slot := range slots {
			current := findSlot(branch, slot.slot)
			if current == nil {
				return bad()
			}
			values[i] = current.value
			status = combine(status, current.status)
		}
		return judgment{value: &application{Function: binding, Args: []term{&recordValue{Type: stateType, Fields: values}}}, typ: typ, status: status}
	}
	return &core.Let{Binding: binding, Value: lambda}, next, body.status
}
func liveSlots(env environment) []*symbol {
	var slots []*symbol
	seen := map[string]bool{}
	for entry := env.head; entry != nil; entry = entry.parent {
		s := entry.symbol
		if seen[s.Name] {
			continue
		}
		seen[s.Name] = true
		if s.slot != 0 {
			slots = append(slots, s)
		}
	}
	slices.Reverse(slots)
	return slots
}
func findSlot(env environment, id uint64) *symbol {
	for entry := env.head; entry != nil; entry = entry.parent {
		if entry.symbol.slot == id {
			return entry.symbol
		}
	}
	return nil
}

func (c *checker) assignment(node *parser.AssignStmt, env environment) (environment, []*core.Let, Status) {
	right := node.Right
	op := node.Op
	if op == token.INC || op == token.DEC || (op != token.ASSIGN && op != token.DEFINE) {
		if len(node.Left) != 1 || ((op != token.INC && op != token.DEC) && len(right) != 1) {
			c.error(node.Range(), "assignment-arity", "compound assignment requires one target and one value")
			return env, nil, Invalid
		}
		binary := token.Token(int(op) - int(token.ADD_ASSIGN) + int(token.ADD))
		var operand parser.Expr
		if op == token.INC || op == token.DEC {
			binary = token.ADD
			if op == token.DEC {
				binary = token.SUB
			}
			operand = &parser.Literal{Span: node.Range(), Kind: token.INT, Text: "1"}
		} else {
			operand = right[0]
		}
		right = []parser.Expr{&parser.BinaryExpr{Span: node.Range(), Op: binary, Left: node.Left[0], Right: operand}}
	}
	targets := make([]*symbol, len(node.Left))
	names := make([]*parser.Ident, len(node.Left))
	types := make([]term, len(node.Left))
	allKnown := true
	newCount := 0
	status := Checked
	seen := map[string]bool{}
	for i, left := range node.Left {
		name, ok := left.(*parser.Ident)
		if !ok {
			c.error(left.Range(), "assignment-target", "only local variable names can be assigned")
			status = Invalid
			allKnown = false
			continue
		}
		names[i] = name
		if name.Name == "_" {
			allKnown = false
			continue
		}
		if seen[name.Name] {
			c.error(name.Range(), "duplicate-assignment", "a variable occurs twice in this assignment")
			status = Invalid
		}
		seen[name.Name] = true
		old := env.lookup(name.Name)
		if op == token.DEFINE && (old == nil || old.frame != env.frame) {
			newCount++
			allKnown = false
			continue
		}
		if old == nil || old.slot == 0 {
			c.error(name.Range(), "assignment-target", "assignment requires a local variable or parameter")
			status = Invalid
			allKnown = false
			continue
		}
		targets[i] = old
		types[i] = old.Type
	}
	if op == token.DEFINE && newCount == 0 {
		c.error(node.Range(), "no-new-variables", ":= requires a new local variable")
		status = Invalid
	}
	var expected term
	if allKnown && len(types) > 0 {
		expected = types[0]
		if len(types) > 1 {
			expected = c.k.MultipleType(types)
		}
	}
	values := c.expand(c.values(right, expected, env))
	if len(values) != len(names) {
		c.error(node.Range(), "assignment-arity", "assignment target and value counts differ")
		status = Invalid
	}
	var bindings []*core.Let
	original := env
	for i, name := range names {
		if name == nil || i >= len(values) {
			continue
		}
		value := values[i]
		status = combine(status, value.status)
		if name.Name == "_" {
			continue
		}
		old := targets[i]
		typ := value.typ
		if old != nil {
			typ = old.Type
			if !c.k.Equal(value.typ, typ) && value.status == Checked {
				c.error(right[min(i, len(right)-1)].Range(), "type-mismatch", "assignment changes the variable's type")
				status = Invalid
			}
		} else if op != token.DEFINE {
			continue
		}
		binding := &symbol{variable: variable{ID: c.fresh(), Name: name.Name, Type: typ}, status: status, typeState: Checked, frame: env.frame, span: name.Range()}
		if name.DisplayName != "" {
			binding.Name, binding.key = name.DisplayName, name.Name
		}
		binding.slot = binding.ID
		if old != nil {
			binding.Name, binding.key = old.Name, old.key
			binding.slot = old.slot
			binding.frame = old.frame
		}

		// Keep tactic obligations in lets so filling a hole repairs every use.
		if status == Checked || c.proof != nil && status == Incomplete {
			binding.status = Checked
			if status == Incomplete {
				binding.obligation = value.value
			}
			binding.value = binding.variable
			binding.definition = value.value
			if c.k.Definitions == nil {
				c.k.Definitions = map[uint64]term{}
			}
			c.k.Definitions[binding.ID] = value.value
			bindings = append(bindings, &core.Let{Binding: binding.variable, Value: value.value})
		}
		env = env.add(binding)
		c.info(name, typ, status, original)
	}
	return env, bindings, status
}
