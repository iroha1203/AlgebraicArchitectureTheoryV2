import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientFixedContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservation

/-! # Coefficient change of the original fixed polynomial observation example -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open AlgebraicGeometry CategoryTheory SemanticChanges
open NativeCopyingTotalConsumers.ObservationFixture (chosen)
open SheafPolynomialBasicExamples (base)

/-- API for the observation example of Theorem 7.6. The supported interchange
square supplies equality of functors. Its images of a state map can have
different endpoint expressions, so we extract a heterogeneous equality. -/
private theorem maps_heq_of_eq {C E : Type*} [Category* C] [Category* E]
    {F G : C ⥤ E} (same : F = G) {A B : C} (H : A ⟶ B) :
    HEq (F.map H) (G.map H) := by
  cases same
  rfl

/-- The original integral observation fixture is pulled back along ℤ → ℚ. -/
def rationalBaseChange : Spec (.of ℚ) ⟶ base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))

/-- The original state collapse remains an arrow fixing the pulled-back value datum. -/
def rationalCollapse := (coefficientTotal chosen larger rationalBaseChange data).map accepted

/-- Dropping the two original observations and passing to rational coefficients
keep the same whole collapse in either order. -/
theorem rationalCollapse_restriction :
    HEq
      ((restrictTotal chosen (data := data) inside ⋙
        coefficientTotal chosen smaller rationalBaseChange data).map accepted)
      ((coefficientTotal chosen larger rationalBaseChange data ⋙
        restrictTotal chosen (data := (SharedModels.pullback rationalBaseChange).obj data) inside).map accepted) :=
  maps_heq_of_eq (coefficientTotal_context chosen inside rationalBaseChange data) accepted

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
