import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingAffineScheme
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointBasicExamples

/-! # Independent actual positive and negative points of the moving scheme

The original nonlinear models and identity descend to a genuine relative
scheme point. All affine points exclude the original nonpreserving candidate
and the Lawful candidate with the wrong prescribed nullary fixed value.
-/
noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingSchemeBasicExamples
open CategoryTheory ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingIdealBasicExamples MovingIdealBoundaryExamples MovingPointBasicExamples

/-- The independent original semantic input determines an actual relative integer scheme point. -/
def identitySchemePoint :
    specOver ℤ ⟶ movingScheme validEquations validEquations quadraticBounds quadraticBounds fixedData :=
  specOverMap identityQuotientPoint

/-- The whole independent pair of models and original identity is recovered from this scheme point. -/
theorem identitySchemePoint_recovers :
    affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData ℤ
      identitySchemePoint = identityTestPoint := by
  dsimp only [identitySchemePoint]
  erw [affineMovingPointEquiv_specOverMap, identityQuotientPoint_recovers]

/-- The actual recovered source model is exactly the independently given original model. -/
theorem identitySchemePoint_source :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData ℤ
      identitySchemePoint).source = model := by
  apply Subtype.ext
  rw [identitySchemePoint_recovers]
  exact MovingSemanticPoint.transport_source_val
    MovingSemanticBasicExamples.identitySemanticPoint fixedData_self.symm

/-- The source is the original actual Part I model on every integer algebra. -/
theorem identitySchemePoint_source_evaluate (U : Type) [CommRing U] [Algebra ℤ U] :
    (affineMovingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData ℤ
      identitySchemePoint).source.evaluate U = model.evaluate U := by
  rw [identitySchemePoint_source]

/-- No affine scheme point can have the complete ambient map of the nonpreserving candidate. -/
theorem no_doubling_schemePoint
    (p : specOver ℤ ⟶ movingScheme validEquations validEquations
      quadraticBounds quadraticBounds fixedData) :
    (movingAffineAlgebraPointEquiv validEquations validEquations
      quadraticBounds quadraticBounds fixedData ℤ p).comp
      (Ideal.Quotient.mkₐ ℤ
        (movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData))
      ≠ doublingPoint :=
  no_doubling_quotient _

/-- Lawful fixed-value mismatch is also excluded by every actual affine scheme point. -/
theorem no_shifted_schemePoint
    (p : specOver ℤ ⟶ movingScheme validEquations validEquations
      quadraticBounds quadraticBounds fixedData) :
    (movingAffineAlgebraPointEquiv validEquations validEquations
      quadraticBounds quadraticBounds fixedData ℤ p).comp
      (Ideal.Quotient.mkₐ ℤ
        (movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData))
      ≠ shiftedPoint :=
  no_shifted_quotient _

end SHIGURE.PolynomialRealizations.MovingSchemeBasicExamples
