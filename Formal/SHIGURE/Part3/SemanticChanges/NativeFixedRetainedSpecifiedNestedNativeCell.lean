import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedNativeData

/-! # Promotion of the named native row for the original context transformation -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}

/-- The named ordinary native row promotes to the original supported-context transformation. -/
theorem nestedNativeContextRows_strong (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    NativeFixedReduct.ordinaryChange (nestedNativeContextRows A inside R) =
      (chosenContextRows A R).change (nestedNativeContextArrow A inside) :=
  NativeFixedReduct.ordinaryTheoryRows_strong (B := A.ContextFamilyᵒᵖ) (I := Jᵒᵖ)
    (chosenContextRows A R) (R := op V) (S := op U) (nestedNativeContextArrow A inside)

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
