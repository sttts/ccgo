import CCGo.Source.Examples
import CCGo.Source.Confluence
import CCGo.Source.SubjectReduction
import CCGo.Source.UniversesFragment
import CCGo.Source.UniversesTrees
import CCGo.Source.InductiveDeclExamples
import CCGo.Source.InductiveDeclVec
import CCGo.Source.DeclarationExample

-- The model and hierarchy arguments remain explicit hypotheses. The axioms
-- audited here are Lean's standard axioms, not new consistency assumptions.
/-- info: 'CCGo.Source.Model.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Model.sound

/-- info: 'CCGo.Source.Model.equalSound' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Model.equalSound

/-- info: 'CCGo.Source.Model.noClosedChurchFalse' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Model.noClosedChurchFalse

/-- info: 'CCGo.Source.SetHierarchy.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.SetHierarchy.consistent

/-- info: 'CCGo.Source.World.eliminateDefinitions' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.World.eliminateDefinitions

/-- info: 'CCGo.Source.World.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.World.consistent

/-- info: 'CCGo.Source.Declarations.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Declarations.sound

/-- info: 'CCGo.Source.Declarations.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Declarations.consistent

/-- info: 'CCGo.Source.instantiate' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.instantiate

/-- info: 'CCGo.Source.zetaPreserves' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.zetaPreserves

/-- info: 'CCGo.Source.preservation' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.preservation

/-- info: 'CCGo.Source.confluence' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.confluence

/-- info: 'CCGo.Source.ComputationalEq.piInjective' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.ComputationalEq.piInjective

/-- info: 'CCGo.Source.typingRegular' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.typingRegular

/-- info: 'CCGo.Source.equalityRegular' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.equalityRegular

/-- info: 'CCGo.Source.compatibleTypeConv' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.compatibleTypeConv

/-- info: 'CCGo.Source.rawZetaPreserves' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.rawZetaPreserves

/-- info: 'CCGo.Source.rawStepPreserves' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.rawStepPreserves

/-- info: 'CCGo.Source.productEqualityNotComputational' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.productEqualityNotComputational

/-- info: 'CCGo.Source.Compatible.toRed' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Compatible.toRed

/-- info: 'CCGo.Source.TreeHierarchy.familySmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.familySmall

/-- info: 'CCGo.Source.TreeHierarchy.iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.iota

/-- info: 'CCGo.Source.TreeHierarchy.recMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.recMem

/-- info: 'CCGo.Source.TreeHierarchy.elimEvidence' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.elimEvidence

/-- info: 'CCGo.Source.Universes.U0Closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.U0Closed

/-- info: 'CCGo.Source.Universes.U1Closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.U1Closed

/-- info: 'CCGo.Source.Universes.piMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.piMem

/-- info: 'CCGo.Source.Universes.Fragment.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.sound

/-- info: 'CCGo.Source.Universes.Fragment.equalSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.equalSound

/-- info: 'CCGo.Source.Universes.Fragment.noClosedChurchFalse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.noClosedChurchFalse

/-- info: 'CCGo.Source.Universes.Fragment.noTopSortIntro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.noTopSortIntro

/-- info: 'CCGo.Source.Universes.Fragment.Typing.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.Typing.erase

/-- info: 'CCGo.Source.Universes.Fragment.Equal.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.Equal.erase

/-- info: 'CCGo.Source.Universes.Fragment.polymorphicIdentityTyped' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Universes.Fragment.polymorphicIdentityTyped

/-- info: 'CCGo.Source.Universes.ConcreteTree.fiberInDataSort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.ConcreteTree.fiberInDataSort

/-- info: 'CCGo.Source.Universes.ConcreteTree.recValueMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.ConcreteTree.recValueMem

/-- info: 'CCGo.Source.Universes.ConcreteTree.recValueIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.ConcreteTree.recValueIota

/-- info: 'CCGo.Source.Universes.ConcreteTree.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.Universes.ConcreteTree.excluded

/-- info: 'CCGo.Source.InductiveDecl.WF.bindingsTyped' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDecl.WF.bindingsTyped

/-- info: 'CCGo.Source.InductiveDecl.realizeFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDecl.realizeFits

/-- info: 'CCGo.Source.InductiveDecl.preservesTyping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDecl.preservesTyping

/-- info: 'CCGo.Source.InductiveDecl.CaseOmission.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDecl.CaseOmission.excludes

/-- info: 'CCGo.Source.InductiveDecl.EmptySwitch.noScrutinee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDecl.EmptySwitch.noScrutinee

/-- info: 'CCGo.Source.TreeHierarchy.declIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.declIota

/-- info: 'CCGo.Source.InductiveDeclExamples.emptyWF' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.emptyWF

/-- info: 'CCGo.Source.InductiveDeclExamples.emptySwitch' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.emptySwitch

/-- info: 'CCGo.Source.InductiveDeclExamples.noClosedEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.noClosedEmpty

/-- info: 'CCGo.Source.InductiveDeclExamples.Vec.wf' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.Vec.wf

/-- info: 'CCGo.Source.InductiveDeclExamples.Vec.memNatSet' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.Vec.memNatSet

/-- info: 'CCGo.Source.InductiveDeclExamples.Vec.natRepInj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.Vec.natRepInj

/-- info: 'CCGo.Source.InductiveDeclExamples.Vec.nilAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.Vec.nilAt

/-- info: 'CCGo.Source.InductiveDeclExamples.Vec.consAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.Vec.consAt

/-- info: 'CCGo.Source.InductiveDeclExamples.Vec.nilExcludedAtSucc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.InductiveDeclExamples.Vec.nilExcludedAtSucc
