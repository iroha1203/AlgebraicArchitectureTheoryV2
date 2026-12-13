import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples

/-! # A quadratic substitution in Proposition 7.9

The term-weight bound gives degree four for two successive quadratic operations.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies

namespace SheafInterpretationExamples

/-- The existing nonlinear target's numerical degree data, copied at the
original primitive names for applying the structural sufficient theorem. -/
def quadraticPrimitiveBounds : PrimitiveDegreeBounds ActualModelExamples.signature :=
  ⟨fun f => match f with | .mix => 2 | .zero => 0 | .observe => 0, fun _ => 2⟩

/-- The generated-cover structural criterion applies to the existing actual
q(q(x)) model, whose exact degree-two failure was independently proved in
`unaryInterpretation_not_exact_two`. It introduces no new example model. -/
theorem unaryInterpretation_four_of_termWeight :
    SheafTranslationDegreeAt NaturalInterpretationDegreeExamples.interpretation quadratic (unaryBounds 4) := by
  letI : Fintype ActualModelExamples.SortName :=
    ⟨{.state, .parameter, .value}, by intro s; cases s <;> decide⟩
  letI : Finite ActualModelExamples.theory.signature.SortType := by
    change Finite ActualModelExamples.SortName
    infer_instance
  have boundsEq : (NaturalInterpretationDegreeExamples.degreeBounds 4).toSheaf = unaryBounds 4 := by
    apply SheafPolynomialDegreeBounds.ext
    · rfl
    · funext q
      exact isEmptyElim q
  rw [← boundsEq]
  apply SheafTranslationDegreeAt.of_termWeight NaturalInterpretationDegreeExamples.interpretation
    quadratic (NaturalInterpretationDegreeExamples.degreeBounds 4) quadraticPrimitiveBounds
  · exact SheafPolynomialQuadraticExamples.quadraticStructure_bounded
  · intro f
    cases f
    change quadraticPrimitiveBounds.termWeight NaturalInterpretationDegreeExamples.twiceQuantity ≤ 4
    decide
  · intro q
    exact isEmptyElim q

end SheafInterpretationExamples
end SHIGURE.PolynomialRealizations
