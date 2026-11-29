package typecheck

import (
	"github.com/sttts/ccgo/core"
	"github.com/sttts/ccgo/parser"
)

type loopContext struct{ exit, again continuation }

// A loop is one recursive helper over its carried slots, never an unrolled AST.
func (c *checker) forStatement(node *parser.ForStmt, expected term, env environment, tail continuation) judgment {
	if node.Init != nil {
		loop := *node
		loop.Init = nil
		inner := env
		inner.frame = c.fresh()
		return c.sequence([]parser.Stmt{node.Init, &loop}, node.Range(), expected, inner, func(branch environment, typ term) judgment {
			outer := env

			// Keep invisible continuation binders after the initializer scope ends.
			var hidden []*symbol
			for entry := branch.head; entry != nil; entry = entry.parent {
				if entry.symbol.Name == "" {
					hidden = append(hidden, entry.symbol)
				}
			}
			for i := len(hidden) - 1; i >= 0; i-- {
				outer = outer.add(hidden[i])
			}
			for _, slot := range liveSlots(env) {
				if latest := findSlot(branch, slot.slot); latest != nil {
					outer = outer.add(latest)
				}
			}
			return tail(outer, typ)
		})
	}
	slots := liveSlots(env)
	params := make([]parameter, len(slots))
	inner := env
	context := &recursionContext{self: c.fresh(), roots: map[uint64]*dataDefinition{}, candidates: map[uint64]bool{}}
	for i, slot := range slots {
		p := parameter{ID: c.fresh(), Name: slot.Name, Type: slot.Type}
		params[i] = p
		updated := *slot
		updated.variable = p
		updated.value = p
		updated.definition = nil
		inner = inner.add(&updated)
		context.parameters = append(context.parameters, p.ID)
		if data, ok := c.k.Reduce(p.Type).(*dataType); ok {
			context.roots[p.ID] = data.Definition
			context.candidates[p.ID] = true
		}
	}
	signature := c.functionType(params, expected)
	self := variable{ID: context.self, Name: "$loop", Type: signature}
	previousRec, previousLoop, previousNext, previousBreak := c.recursive, c.loop, c.continuation, c.breakTarget
	var exitBinding *core.Let
	var exitNext continuation
	exitState := Checked
	exit := func(branch environment, typ term) judgment {
		if exitNext == nil {
			savedRec, savedLoop, savedNext, savedBreak := c.recursive, c.loop, c.continuation, c.breakTarget
			c.recursive, c.loop, c.continuation, c.breakTarget = previousRec, previousLoop, previousNext, previousBreak
			exitBinding, exitNext, exitState = c.join(env, expected, tail)
			c.recursive, c.loop, c.continuation, c.breakTarget = savedRec, savedLoop, savedNext, savedBreak
		}
		return exitNext(branch, typ)
	}
	invoke := func(branch environment, typ term) judgment {
		args := make([]term, len(slots))
		status := Checked
		for i, slot := range slots {
			current := findSlot(branch, slot.slot)
			if current == nil {
				return bad()
			}
			args[i] = current.value
			status = combine(status, current.status)
		}
		context.used = true
		return judgment{value: &application{Function: self, Args: args}, typ: typ, status: status}
	}
	again := func(branch environment, typ term) judgment {
		if node.Post != nil {
			return c.sequence([]parser.Stmt{node.Post}, node.Post.Range(), typ, branch, invoke)
		}
		return invoke(branch, typ)
	}
	loop := &loopContext{exit: exit, again: again}
	c.recursive, c.loop, c.continuation, c.breakTarget = context, loop, again, exit
	var body judgment
	if node.Condition == nil {
		body = c.branchBlock(node.Body, expected, inner)
	} else {
		condition := c.check(node.Condition, primitive("bool"), inner)
		if known, ok := c.k.Reduce(condition.value).(literal); ok && known.Type == "bool" {
			if known.Text == "true" {
				body = c.branchBlock(node.Body, expected, inner)
			} else {
				body = exit(inner, expected)
				savedNext, savedLoop := c.continuation, c.loop
				c.continuation = exit
				c.loop = &loopContext{exit: exit, again: exit}
				unreachable := c.branchBlock(node.Body, expected, inner)
				body.status = combine(body.status, unreachable.status)
				c.continuation, c.loop = savedNext, savedLoop
			}
			body.status = combine(body.status, condition.status)
		} else {
			cases := []parser.Case{
				{Span: node.Body.Range(), Statements: node.Body.Statements},
				{Span: node.Range()},
			}
			body = c.booleanLoop(condition, cases, expected, inner, again, exit)

		}
	}
	c.recursive, c.loop, c.continuation, c.breakTarget = previousRec, previousLoop, previousNext, previousBreak
	lambda := &functionValue{Type: signature, Body: body.value}
	if context.used {
		lambda.Self = self.ID
		found := false
		for i, p := range params {
			if context.roots[p.ID] != nil {
				lambda.Decreasing = i
				if core.CheckRecursion(lambda) == nil {
					found = true
					break
				}
			}
		}
		if !found && body.status == Checked {
			c.error(node.Range(), "termination", "cannot prove structural decrease for every next loop state")
			body.status = Invalid
		}
	}

	args := make([]term, len(slots))
	for i, slot := range slots {
		args[i] = slot.value
	}
	value := term(&application{Function: lambda, Args: args})
	if exitBinding != nil {
		exitBinding.Body = value
		value = exitBinding
	}
	return judgment{value: value, typ: expected, status: combine(body.status, exitState)}
}

func (c *checker) booleanLoop(condition judgment, cases []parser.Case, expected term, env environment, again, exit continuation) judgment {
	arms := make([]core.CaseArm, 2)
	state := condition.status
	for i, clause := range cases {
		truth := "true"
		next := again
		index := 1
		if i == 1 {
			truth = "false"
			next = exit
			index = 0
		}
		inner := env
		if variable, ok := condition.value.(variable); ok {
			inner = c.refine(inner, variable.ID, literal{Type: "bool", Text: truth})
		}
		body := c.sequence(clause.Statements, clause.Range(), expected, inner, next)
		arms[index].Body = body.value
		state = combine(state, body.status)
	}
	return judgment{value: c.k.NewCase(condition.value, expected, arms), typ: expected, status: state}
}
