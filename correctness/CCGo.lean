import CCGo.Examples
import CCGo.Source.Audit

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
