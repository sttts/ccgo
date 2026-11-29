import CCGo.Examples
import CCGo.Source.Examples
import CCGo.Source.Confluence

-- Keep the axiom audit in the default build. These checks also reject sorryAx.
/-- info: 'CCGo.Logic.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Logic.sound

/-- info: 'CCGo.Logic.consistent' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Logic.consistent

/-- info: 'CCGo.Logic.churchConsistent' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Logic.churchConsistent

/-- info: 'CCGo.Logic.emptySumConsistent' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Logic.emptySumConsistent

/-- info: 'CCGo.Examples.noEmptySwitch' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Examples.noEmptySwitch

/-- info: 'CCGo.Inductive.noSelfCall' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Inductive.noSelfCall

/-- info: 'CCGo.Examples.boxIota' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Examples.boxIota

/-- info: 'CCGo.Inductive.Payload.roundTrip' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Inductive.Payload.roundTrip

-- Hypotheses on the set hierarchy appear in the theorem's type. They are
-- distinct from the Lean axioms used to construct the graph interpretation.
/-- info: 'CCGo.Source.Model.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Model.sound

/-- info: 'CCGo.Source.Model.equalSound' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.Model.equalSound

/-- info: 'CCGo.Source.World.eliminateDefinitions' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.World.eliminateDefinitions

/-- info: 'CCGo.Source.preservation' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.preservation

/-- info: 'CCGo.Source.zetaPreserves' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.zetaPreserves

/-- info: 'CCGo.Source.World.consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.World.consistent

/-- info: 'CCGo.Source.TreeHierarchy.recMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.recMem

/-- info: 'CCGo.Source.TreeHierarchy.iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.iota

/-- info: 'CCGo.Source.TreeHierarchy.elimEvidence' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.TreeHierarchy.elimEvidence

/-- info: 'CCGo.Source.confluence' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.confluence

/-- info: 'CCGo.Source.ComputationalEq.piInjective' does not depend on any axioms -/
#guard_msgs in
#print axioms CCGo.Source.ComputationalEq.piInjective
