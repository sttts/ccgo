package typecheck

import (
	stdcontext "context"
	"errors"
	"fmt"
	"slices"
	"time"

	"github.com/sttts/ccgo/core"
	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/tactic"
)

// Limits are shared by an entire by construction, including failed alternatives.
// Zero fields select defaults. Kernel conversion has its own non-refundable fuel.
type Limits struct {
	Steps, Depth, Goals, Nodes, Trace int
	Timeout                           time.Duration
}
type CheckOptions struct {
	Context  stdcontext.Context
	Limits   Limits
	Registry *tactic.Registry
}

type proofGoal struct {
	*core.GoalDeclaration
	label        string
	span         parser.Span
	env          environment
	presentation term
	parent       *proofGoal
	children     []*proofGoal
}

func (g *proofGoal) public() Goal {
	typ := g.Type
	if g.presentation != nil {
		typ = g.presentation
	}
	return Goal{ID: g.ID, Label: g.label, Span: g.span, Expected: display(typ), Context: context(g.env.head)}
}
func (g *proofGoal) descends(root *proofGoal) bool {
	for p := g; p != nil; p = p.parent {
		if p == root {
			return true
		}
	}
	return false
}

type proofSession struct {
	c                   *checker
	goals               []*proofGoal
	focus               *proofGoal
	frame               *syntaxFrame
	owners              map[string]*syntaxFrame
	quotations          map[parser.Expr]*syntaxFrame
	hostScopes          map[uint64]*syntaxFrame
	hostGoals           map[uint64]tactic.Goal
	hostRefs            map[string]*symbol
	constraints         []proofConstraint
	steps, depth, nodes int
	allocated, traces   int
	limits              Limits
	deadline            time.Time
	span                parser.Span
	alive               bool
	abort               error
}

type proofConstraint struct {
	left, right term
	span        parser.Span
}
type tacticError struct {
	message     string
	span        parser.Span
	interrupted bool
}

func (e *tacticError) Error() string { return e.message }
func failure(format string, args ...any) error {
	return &tacticError{message: fmt.Sprintf(format, args...)}
}
func interrupted(err error) bool { var e *tacticError; return errors.As(err, &e) && e.interrupted }

func newProofSession(c *checker) *proofSession {
	l := c.options.Limits
	if l.Steps <= 0 {
		l.Steps = 10000
	}
	if l.Depth <= 0 {
		l.Depth = 128
	}
	if l.Goals <= 0 {
		l.Goals = 4096
	}
	if l.Nodes <= 0 {
		l.Nodes = 100000
	}
	if l.Trace <= 0 {
		l.Trace = 20000
	}
	if l.Timeout <= 0 {
		l.Timeout = 2 * time.Second
	}
	return &proofSession{c: c, limits: l, deadline: time.Now().Add(l.Timeout), owners: map[string]*syntaxFrame{}, quotations: map[parser.Expr]*syntaxFrame{}, hostScopes: map[uint64]*syntaxFrame{}, hostGoals: map[uint64]tactic.Goal{}, hostRefs: map[string]*symbol{}, alive: true}
}
func (s *proofSession) tick() error {
	if s.abort != nil {
		return s.abort
	}
	s.steps++
	if !s.alive {
		return &tacticError{message: "expired tactic session", interrupted: true}
	}
	if ctx := s.c.options.Context; ctx != nil && ctx.Err() != nil {
		s.abort = &tacticError{message: ctx.Err().Error(), interrupted: true}
		return s.abort
	}
	if s.steps > s.limits.Steps || s.depth > s.limits.Depth || s.allocated > s.limits.Goals || s.nodes > s.limits.Nodes || s.traces > s.limits.Trace || time.Now().After(s.deadline) || s.c.k.Exhausted {
		s.abort = &tacticError{message: "Lean Go tactic resource limit exceeded", interrupted: true}
		return s.abort
	}
	return nil
}
func (s *proofSession) newGoal(span parser.Span, typ term, env environment, parent *proofGoal, label string) *proofGoal {
	s.allocated++
	g := &proofGoal{GoalDeclaration: &core.GoalDeclaration{ID: s.c.fresh(), Type: typ, Context: goalContext(env)}, span: span, env: env, parent: parent, label: label}
	s.goals = append(s.goals, g)
	if parent != nil {
		parent.children = append(parent.children, g)
	}
	s.c.goals = append(s.c.goals, pendingGoal{proof: g})
	return g
}
func (s *proofSession) hole(node *parser.Hole, expected term, env environment) judgment {
	if expected == nil || isUnknown(expected) {
		s.c.error(node.Range(), "tactic-hole-type", "a tactic hole needs an expected type; add a type annotation")
		return bad()
	}
	span := node.Range()
	if span.Start.Filename == "" {
		span = s.span
	}
	g := s.newGoal(span, expected, env, s.main(), "")
	return judgment{value: goalRef(g), typ: expected, status: Incomplete}
}
func isUnknown(t term) bool { _, ok := t.(unknown); return t == nil || ok }
func (s *proofSession) open(root *proofGoal) []*proofGoal {
	var result []*proofGoal
	var visit func(*proofGoal)
	visit = func(g *proofGoal) {
		if g.Value == nil {
			result = append(result, g)
		}
		for _, child := range g.children {
			visit(child)
		}
	}
	if root != nil {
		visit(root)
	}
	return result
}
func (s *proofSession) main() *proofGoal {
	goals := s.open(s.focus)
	if len(goals) == 0 {
		return nil
	}
	return goals[0]
}
func (s *proofSession) publicGoals() []Goal {
	result := []Goal{}
	for _, g := range s.open(s.focus) {
		result = append(result, g.public())
	}
	return result
}

func (c *checker) by(node *parser.ByExpr, expected term, env environment) judgment {
	if isUnknown(expected) {
		c.error(node.Range(), "tactic-expected-type", "by requires an expected type; add a type annotation")
		return bad()
	}
	s := c.proof
	outer := s == nil
	if outer {
		s = newProofSession(c)
		c.proof = s
		c.k.AssignGoal = s.unifyGoal
		defer func() { s.alive = false; c.proof = nil; c.k.AssignGoal = nil }()
	}
	previousFocus, previousFrame := s.focus, s.frame
	firstInfo := len(c.result.Infos)
	root := s.newGoal(node.Range(), expected, env, s.main(), "goal")
	s.focus = root
	if s.frame == nil {
		s.frame = &syntaxFrame{globals: env, args: map[string]tacticArgument{}}
	}
	if frame, quoted := s.quotations[node]; quoted {
		s.frame = frame
	}
	initialEnd := node.Body.End
	if len(node.Body.Commands) > 0 {
		initialEnd = node.Body.Commands[0].Start
	}
	initial := s.publicGoals()
	s.traces++
	c.result.ProofStates = append(c.result.ProofStates, ProofState{Span: parser.Span{Start: node.Start, End: initialEnd}, Until: initialEnd.Offset, Before: initial, After: initial})
	failed := false
	for i, command := range node.Body.Commands {
		err := s.command(command, s.frame)
		s.checkpointEnd(node.Body, i)
		if err != nil {
			s.report(command, err)
			failed = true
			if interrupted(err) {
				break
			}
		}
	}
	state := Checked
	if len(s.open(root)) != 0 || uncertain(goalRef(root)) {
		state = Incomplete
	}
	if failed {
		state = Invalid
	}
	var value term = goalRef(root)
	if state == Checked {
		value = c.k.Substitute(value, nil)
	}
	if outer && state == Checked {
		oldRigid := c.k.Rigid
		c.k.Rigid = true
		for _, constraint := range s.constraints {
			if uncertain(constraint.left) || uncertain(constraint.right) || !c.k.Equal(constraint.left, constraint.right) {
				c.error(constraint.span, "tactic-constraint", "an elaboration constraint remains unsolved: "+display(constraint.left)+" = "+display(constraint.right))
				state = Invalid
				break
			}
		}
		if err := c.verifyProof(value, expected, env); err != nil || c.k.Exhausted {
			c.error(node.Range(), "tactic-kernel-check", "generated term did not pass final kernel checking: "+fmt.Sprint(err))
			state = Invalid
		}
		c.k.Rigid = oldRigid
	}
	if state == Checked {
		for i := firstInfo; i < len(c.result.Infos); i++ {
			if c.result.Infos[i].Status == Incomplete {
				c.result.Infos[i].Status = Checked
			}
			if c.result.Infos[i].value != nil {
				c.result.Infos[i].value = c.k.Substitute(c.result.Infos[i].value, nil)
			}
			c.result.Infos[i].typ = c.k.Substitute(c.result.Infos[i].typ, nil)
		}
	}
	s.focus, s.frame = previousFocus, previousFrame
	return judgment{value: value, typ: expected, status: state}
}

// Snapshots exclude fuel, deadlines and fresh identities. Backtracking never
// refunds computation, and all inference assignments are restored on failure.
type goalSnapshot struct {
	goal                *proofGoal
	value, presentation term
	children            []*proofGoal
}
type metaSnapshot struct {
	meta          *meta
	typ, solution term
	locked        bool
}
type proofSnapshot struct {
	goals                               []goalSnapshot
	metas                               []metaSnapshot
	focus                               *proofGoal
	frame                               *syntaxFrame
	pending, infos, diagnostics, states int
	constraints                         int
	definitions                         map[uint64]term
}

func (s *proofSession) snapshot() proofSnapshot {
	snap := proofSnapshot{focus: s.focus, frame: s.frame, pending: len(s.c.goals), infos: len(s.c.result.Infos), diagnostics: len(s.c.result.Diagnostics), states: len(s.c.result.ProofStates), constraints: len(s.constraints)}
	if s.c.k.Definitions != nil {
		snap.definitions = map[uint64]term{}
		for id, value := range s.c.k.Definitions {
			snap.definitions[id] = value
		}
	}
	seen := map[term]bool{}
	var walk func(term)
	walk = func(t term) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		if m, ok := t.(*meta); ok {
			snap.metas = append(snap.metas, metaSnapshot{m, m.Type, m.Solution, m.Locked})
		}
		for _, child := range termChildren(t) {
			walk(child)
		}
	}
	for _, g := range s.goals {
		snap.goals = append(snap.goals, goalSnapshot{g, g.Value, g.presentation, slices.Clone(g.children)})
		walk(g.Type)
		walk(g.Value)
		for e := g.env.head; e != nil; e = e.parent {
			walk(e.symbol.Type)
			walk(e.symbol.value)
		}
	}
	for _, constraint := range s.constraints {
		walk(constraint.left)
		walk(constraint.right)
	}
	return snap
}
func (s *proofSession) restore(snap proofSnapshot) {
	for _, old := range snap.goals {
		old.goal.Value, old.goal.presentation, old.goal.children = old.value, old.presentation, old.children
	}
	for _, old := range snap.metas {
		old.meta.Type, old.meta.Solution, old.meta.Locked = old.typ, old.solution, old.locked
	}
	s.goals = s.goals[:len(snap.goals)]
	s.focus, s.frame = snap.focus, snap.frame
	s.c.goals = s.c.goals[:snap.pending]
	s.c.result.Infos = s.c.result.Infos[:snap.infos]
	s.c.result.Diagnostics = s.c.result.Diagnostics[:snap.diagnostics]
	s.c.result.ProofStates = s.c.result.ProofStates[:snap.states]
	s.constraints = s.constraints[:snap.constraints]
	s.c.k.Definitions = snap.definitions
}
func (s *proofSession) transaction(body func() error) (err error) {
	if err = s.tick(); err != nil {
		return err
	}
	snap := s.snapshot()
	defer func() {
		if p := recover(); p != nil {
			err = &tacticError{message: fmt.Sprintf("host tactic panic: %v", p), interrupted: true}
			s.abort = err
		}
		if err != nil {
			s.restore(snap)
		}
	}()
	err = body()
	if limit := s.tick(); limit != nil {
		err = limit
	}
	if s.abort != nil {
		err = s.abort
	}
	return err
}

func (s *proofSession) unifyGoal(ref *goalReference, value term) bool {
	g := s.lookupGoal(ref.Goal)
	if g == nil {
		return false
	}
	if uncertain(value) {
		return false
	}
	inverse := map[uint64]term{}
	for id, arg := range ref.Arguments {
		v, ok := arg.(variable)
		if !ok {
			return false
		}
		if _, duplicate := inverse[v.ID]; duplicate {
			return false
		}
		for e := g.env.head; e != nil; e = e.parent {
			if e.symbol.ID == id {
				inverse[v.ID] = e.symbol.variable
				break
			}
		}
	}
	if len(inverse) != 0 {
		value = s.c.k.Substitute(value, inverse)
	}
	snapshot := s.snapshot()
	if s.assign(g, value) != nil {
		s.restore(snapshot)
		return false
	}
	return true
}
func (s *proofSession) assign(g *proofGoal, value term) error {
	if err := s.tick(); err != nil {
		return err
	}
	if g == nil || g.Value != nil {
		return failure("there is no open goal")
	}
	seen := map[term]bool{}
	var occurs func(term) bool
	occurs = func(t term) bool {
		if t == nil || seen[t] {
			return false
		}
		seen[t] = true
		if ref, ok := t.(*goalReference); ok && ref.Goal == g.GoalDeclaration {
			return true
		}
		for _, child := range termChildren(t) {
			if occurs(child) {
				return true
			}
		}
		return false
	}
	if occurs(value) {
		return failure("cyclic goal assignment")
	}
	if !s.c.k.Allowed(value, 0, g.env.allowed(), nil) {
		return failure("goal assignment escapes its context")
	}
	if !s.c.k.Equal(s.c.k.TypeOf(value), g.Type) {
		return failure("goal assignment has type %s, expected %s", display(s.c.k.TypeOf(value)), display(g.Type))
	}
	g.Value = value
	return nil
}

func (s *proofSession) report(command *parser.TacticCommand, err error) {
	if command.Invalid {
		return
	}
	span, code := command.Range(), "tactic-failure"
	var e *tacticError
	if errors.As(err, &e) {
		if e.span.Start.Filename != "" {
			span = e.span
		}
		if e.interrupted {
			code = "tactic-interrupted"
		}
	}
	if s.c.k.Exhausted {
		code = "resource-limit"
	}
	var related []RelatedDiagnostic
	if span.Start.Filename != command.Start.Filename {
		related = append(related, RelatedDiagnostic{Span: span, Message: err.Error()})
		span = command.Range()
	}
	s.c.error(span, code, err.Error())
	if len(related) > 0 && len(s.c.result.Diagnostics) > 0 {
		s.c.result.Diagnostics[len(s.c.result.Diagnostics)-1].Related = related
	}
}

func (s *proofSession) run(block *parser.TacticBlock, frame *syntaxFrame) error {
	for i, command := range block.Commands {
		err := s.command(command, frame)
		s.checkpointEnd(block, i)
		if err != nil {
			return err
		}
	}
	return nil
}

func (s *proofSession) checkpointEnd(block *parser.TacticBlock, index int) {
	until := block.End.Offset
	if index+1 < len(block.Commands) {
		until = block.Commands[index+1].Start.Offset
	}
	s.c.result.ProofStates[len(s.c.result.ProofStates)-1].Until = until
}
func (s *proofSession) command(command *parser.TacticCommand, frame *syntaxFrame) error {
	s.traces++
	before := s.publicGoals()
	previousSpan, previousFrame := s.span, s.frame
	s.span, s.frame = command.Range(), frame
	s.depth++
	err := s.transaction(func() error { return s.invoke(command, frame) })
	s.depth--
	s.c.result.ProofStates = append(s.c.result.ProofStates, ProofState{Span: command.Range(), Before: before, After: s.publicGoals(), Failed: err != nil})
	s.span, s.frame = previousSpan, previousFrame
	return err
}
