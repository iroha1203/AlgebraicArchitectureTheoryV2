import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryTotalSquare

/-! # The commuting square in the form used by the ordinary row-state readout -/

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory Opposite

/-- Apply an ordinary commuting row square through the canonical maps used by state readouts. -/
theorem ordinaryCanonicalTotalSquare {I : Type*} [Category I]
    {A B C D : Iᵒᵖ ⥤ Cat} {top : A ⟶ B} {right : B ⟶ D} {left : A ⟶ C} {bottom : C ⟶ D}
    (square : top ≫ right = left ≫ bottom) :
    canonicalOrdinaryMap top ⋙ canonicalOrdinaryMap right =
      canonicalOrdinaryMap left ⋙ canonicalOrdinaryMap bottom :=
  ordinaryTotalSquare square

end SHIGURE.SemanticChanges.NativeFixedReduct
