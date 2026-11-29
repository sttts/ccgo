import CCGo.Source.Declarations
import CCGo.Source.InductiveDeclExamples

namespace CCGo.Source.DeclarationExample
open Term InductiveDeclExamples

-- The first name is a transparent alias for the Church encoding of False.
private abbrev aliasSub := extend (falseType : Term Empty) (Empty.elim : Empty → Term Empty)

private theorem withAlias : Declarations nil aliasSub :=
  .define .empty (.sort 0) falseType (.sort 0) (.pi (j := 0) (.sort 0) (.var none))

-- The declaration uses that alias in the field specifying its constructors.
private def family : InductiveDecl (Option Empty) :=
  { emptyDecl.ren (some : Empty → Option Empty) with shapes := .var none }

private example : family.expand aliasSub = emptyDecl := rfl

private abbrev familySub := liftSub (liftSub (liftSub aliasSub))

private theorem withFamily : Declarations (emptyDecl.recCtx nil 0) familySub :=
  .family withAlias family 0 emptyAdmissible

-- The third declaration gives the generated recursor a transparent name.
-- Its type really mentions the earlier family and constructor dispatcher.
private abbrev recType := (family.recBinding 0).ren some

private abbrev recSub := extend (.var none : Term (Option (Option (Option Empty)))) familySub

theorem declarations : Declarations (emptyDecl.recCtx nil 0) recSub := by
  obtain ⟨s, formed⟩ := (emptyWF.bindingsTyped 0).2.2
  exact .define withFamily recType (.var none)
    (Mode.weaken formed (emptyDecl.recBinding 0)) (Typing.var none)

-- The new alias and the original recursor coincide after expansion.
example : declarations.Checks (.var none) (recType.ren some) := Typing.var none

example (S : TreeHierarchy V) (t : Term _) : ¬ declarations.Checks t falseType :=
  declarations.consistent S t

end CCGo.Source.DeclarationExample
