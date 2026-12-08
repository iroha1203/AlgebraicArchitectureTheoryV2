import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTheoryRows

/-! # The original native ordinary tensor context row and cell -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  {U V : ChosenContextFamily ident} (inside : U ≤ V)

/-- The original supported inclusion is a contravariant context arrow. -/
abbrev nestedNativeContextArrow : op V ⟶ op U := (homOfLE inside).op

/-- The ordinary transformation of the original selected native model rows. -/
def nestedNativeContextRows (R : CommAlgCat.{u} k) :
    (chosenContextRows ident R).row (op V) ⟶ (chosenContextRows ident R).row (op U) :=
  NativeFixedReduct.ordinaryTheoryRows (B := (ChosenContextFamily ident)ᵒᵖ) (I := Jᵒᵖ)
    (chosenContextRows ident R) (R := op V) (S := op U) (nestedNativeContextArrow ident inside)

/-- The same original native context action, promoted to its strong transformation. -/
theorem nestedNativeContextRows_strong (R : CommAlgCat.{u} k) :
    NativeFixedReduct.ordinaryChange (nestedNativeContextRows ident inside R) =
      (chosenContextRows ident R).change (nestedNativeContextArrow ident inside) :=
  NativeFixedReduct.ordinaryTheoryRows_strong (B := (ChosenContextFamily ident)ᵒᵖ) (I := Jᵒᵖ)
    (chosenContextRows ident R) (R := op V) (S := op U) (nestedNativeContextArrow ident inside)

/-- The original native context/theory cell evaluated through the named context arrow. -/
abbrev nestedNativeContextCell (R : CommAlgCat.{u} k) {i l : J} (f : i ⟶ l) :=
  Cat.Hom.toNatIso
    (((chosenContextRows ident R).change (nestedNativeContextArrow ident inside)).naturality f.op.toLoc)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
