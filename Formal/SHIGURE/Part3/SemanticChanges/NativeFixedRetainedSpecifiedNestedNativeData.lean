import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTheoryRows

/-! # Named native row data for supported nested specified contexts -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}

/-- The original inclusion as a contravariant morphism of the two supported contexts. -/
abbrev nestedNativeContextArrow (inside : U ≤ V) : op V ⟶ op U := (homOfLE inside).op

/-- The original ordinary transformation of selected native model rows. -/
def nestedNativeContextRows (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    (chosenContextRows A R).row (op V) ⟶ (chosenContextRows A R).row (op U) :=
  NativeFixedReduct.ordinaryTheoryRows (B := A.ContextFamilyᵒᵖ) (I := Jᵒᵖ)
    (chosenContextRows A R) (R := op V) (S := op U) (nestedNativeContextArrow A inside)

/-- The original context cell is read from the same named supported inclusion. -/
abbrev nestedNativeContextCell (inside : U ≤ V) (R : CommAlgCat.{u} k) {i l : J} (f : i ⟶ l) :=
  Cat.Hom.toNatIso (((chosenContextRows A R).change (nestedNativeContextArrow A inside)).naturality f.op.toLoc)

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
