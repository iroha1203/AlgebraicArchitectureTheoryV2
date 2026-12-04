import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingIdealBoundaryExamples

/-! # Quotient points recover independent actual inputs and reject semantic failures

The positive point is descended from the original nonlinear models and their
independent identity. Both the nonpreserving doubling candidate and the
Lawful shifted candidate fail to lift to quotient points with their original
ambient maps.
-/
noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingPointBasicExamples
open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingSemanticBasicExamples MovingIdealBasicExamples MovingIdealBoundaryExamples

/-- The integer self-algebra leaves the prescribed whole fixed family unchanged. -/
theorem fixedData_self : fixedData.baseChange (algebraMap ℤ ℤ) = fixedData := by
  apply MovingFixedData.ext
    (D := fixedData.baseChange (algebraMap ℤ ℤ)) (E := fixedData) rfl rfl
  exact fixedData_baseChange_self

/-- Regard the original independent semantic input as an integer test-algebra point. -/
def identityTestPoint :
    MovingTestSemanticPoint (S := ℤ) validEquations validEquations
      quadraticBounds quadraticBounds fixedData :=
  identitySemanticPoint.transport fixedData_self.symm

/-- Descend the independent original models and identity to a genuine quotient-ring point. -/
def identityQuotientPoint :
    MovingCoordinateRing validEquations validEquations quadraticBounds quadraticBounds fixedData
      →ₐ[ℤ] ℤ :=
  (movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData).symm
    identityTestPoint

/-- The whole independent point, including both original models and H, is recovered. -/
theorem identityQuotientPoint_recovers :
    movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData
      identityQuotientPoint = identityTestPoint :=
  (movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData).apply_symm_apply identityTestPoint

/-- The source recovered through the quotient is the complete original nonlinear family. -/
theorem identityQuotientPoint_source :
    (movingPointEquiv validEquations validEquations quadraticBounds quadraticBounds fixedData
      identityQuotientPoint).source.val = natural := by
  rw [identityQuotientPoint_recovers]
  exact MovingSemanticPoint.transport_source_val identitySemanticPoint fixedData_self.symm

/-- A candidate failing original primitive preservation cannot lift with its full ambient map. -/
theorem no_doubling_quotient
    (q : MovingCoordinateRing validEquations validEquations quadraticBounds quadraticBounds
      fixedData →ₐ[ℤ] ℤ) :
    q.comp (Ideal.Quotient.mkₐ ℤ
      (movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData))
        ≠ doublingPoint := by
  intro same
  have kills := (movingQuotientPointEquiv validEquations validEquations
    quadraticBounds quadraticBounds fixedData ℤ q).property
  change movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData
    ≤ RingHom.ker (q.comp (Ideal.Quotient.mkₐ ℤ
      (movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData))).toRingHom at kills
  rw [same] at kills
  exact doublingPoint_not_kills_ideal kills

/-- Lawful identity-preserving endpoints with the wrong nullary fixed value cannot lift either. -/
theorem no_shifted_quotient
    (q : MovingCoordinateRing validEquations validEquations quadraticBounds quadraticBounds
      fixedData →ₐ[ℤ] ℤ) :
    q.comp (Ideal.Quotient.mkₐ ℤ
      (movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData))
        ≠ shiftedPoint := by
  intro same
  have kills := (movingQuotientPointEquiv validEquations validEquations
    quadraticBounds quadraticBounds fixedData ℤ q).property
  change movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData
    ≤ RingHom.ker (q.comp (Ideal.Quotient.mkₐ ℤ
      (movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData))).toRingHom at kills
  rw [same] at kills
  exact shiftedPoint_not_kills_ideal kills

end SHIGURE.PolynomialRealizations.MovingPointBasicExamples
