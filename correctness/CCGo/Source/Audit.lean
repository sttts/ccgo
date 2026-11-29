import CCGo.Source.Examples
import CCGo.Source.Confluence
import CCGo.Source.SubjectReduction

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
