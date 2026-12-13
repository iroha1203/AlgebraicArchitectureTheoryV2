import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticAction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingAffine
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingExample

/-! # Nonlinear arithmetic tests on the actual scheme and under arbitrary allowed bases -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticMovingExample

open CategoryTheory ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples

/-- The point of the closed subscheme retains both quadratic models and the original change. -/
theorem affine_recovers :
    (affineArithmeticMovingPointEquiv validEquations validEquations quadraticBounds
      quadraticBounds fixedData (laws 2) (laws 2) ℤ (specOverMap liftPoint)).val = point := by
  rw [affineArithmeticMovingPointEquiv_specOverMap]
  exact liftPoint_recovers

variable (g : MovingBasisGroup (fixedData.baseChange (algebraMap ℤ ℤ)))

/-- A new basis always admits a lift to the same closed arithmetic locus. -/
theorem affine_changeBasis :
    ∃ f : specOver ℤ ⟶ arithmeticMovingScheme validEquations validEquations
        quadraticBounds quadraticBounds fixedData (laws 2) (laws 2),
      (affineArithmeticMovingPointEquiv validEquations validEquations quadraticBounds
        quadraticBounds fixedData (laws 2) (laws 2) ℤ f).val = point.changeBasis g := by
  let p : ArithmeticMovingPoint validEquations validEquations quadraticBounds quadraticBounds
      fixedData (laws 2) (laws 2) ℤ := ⟨point, endpoints.1⟩
  obtain ⟨f, h⟩ := (affineArithmeticMovingPointEquiv validEquations validEquations
    quadraticBounds quadraticBounds fixedData (laws 2) (laws 2) ℤ).surjective
      (p.changeBasis validEquations validEquations quadraticBounds quadraticBounds
        fixedData (laws 2) (laws 2) g)
  exact ⟨f, congrArg Subtype.val h⟩

/-- No permitted pair of bases can repair the incorrect source coefficient. -/
theorem affine_bad_source (f : specOver ℤ ⟶ arithmeticMovingScheme validEquations
    validEquations quadraticBounds quadraticBounds fixedData (laws 1) (laws 2)) :
    (affineArithmeticMovingPointEquiv validEquations validEquations quadraticBounds
      quadraticBounds fixedData (laws 1) (laws 2) ℤ f).val ≠ point.changeBasis g := by
  intro h
  apply endpoints.2.1
  apply ((NaturalLinearComparison.ofBasis point g).satisfiesLaws_iff validEquations
    validEquations quadraticBounds quadraticBounds fixedData (laws 1) (laws 2)).mpr
  rw [← h]
  exact Subtype.property _

end SHIGURE.PolynomialRealizations.ArithmeticMovingExample
