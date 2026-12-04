import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingIdealSemantics
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveDegenerateExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFixedMismatchExamples

/-! # Actual positive and negative points of the combined moving ideal

The original nonlinear model and its identity satisfy every Law, preservation
and fixed coefficient equation. State doubling has the same Lawful, bounded,
fixed endpoints but is excluded by the actual preservation generators.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.MovingIdealBasicExamples

open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples

/-- The entire independently specified positive raw point has an ambient algebra point. -/
def identityPoint : MovingPrimitiveRing ℤ (Interpretation.identity theory)
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds fixedData.fixedSorts →ₐ[ℤ] ℤ :=
  (movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ).symm identityRawPoint

/-- Its full three-component point is recovered, with no selected coefficient loss. -/
theorem identityPoint_recovers :
    movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ identityPoint =
      identityRawPoint := Equiv.apply_symm_apply _ _

/-- The separate negative candidate is also a point of the unconstrained ambient. -/
def doublingPoint : MovingPrimitiveRing ℤ (Interpretation.identity theory)
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds fixedData.fixedSorts →ₐ[ℤ] ℤ :=
  (movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ).symm doublingRawPoint

/-- The whole original state-doubling candidate is read back. -/
theorem doublingPoint_recovers :
    movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ doublingPoint =
      doublingRawPoint := Equiv.apply_symm_apply _ _

/-- Identity scalar restriction preserves the actual independent fixed primitive data. -/
theorem fixedData_baseChange_self : fixedData.data.baseChange (algebraMap ℤ ℤ) = fixedData.data :=
  NaturalStructure.baseChange_id _

/-- The original target coefficient array, like the source, recovers the independent model. -/
theorem identity_target :
    identityRawPoint.targetStructure quadraticBounds quadraticBounds fixedData = natural :=
  quadraticCoefficients_recovers

/-- The actual positive point satisfies the entire combined ideal, not only preservation. -/
theorem identityPoint_kills_ideal :
    movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData ≤
      RingHom.ker identityPoint.toRingHom := by
  apply (movingChangeIdeal_le_ker_iff_semantics validEquations validEquations
    quadraticBounds quadraticBounds fixedData identityPoint).2
  dsimp only [identityPoint]
  erw [Equiv.apply_symm_apply, MovingPrimitiveDegenerateExamples.identity_source,
    identity_target, fixedData_baseChange_self]
  exact ⟨natural_laws, natural_laws, identityRawPoint_preserves, source_fixed, source_fixed⟩

/-- The negative point still has the same entire independent source structure. -/
theorem doubling_source :
    doublingRawPoint.sourceStructure quadraticBounds quadraticBounds fixedData = natural :=
  quadraticCoefficients_recovers

/-- Its target likewise has the original model's complete primitive structure. -/
theorem doubling_target :
    doublingRawPoint.targetStructure quadraticBounds quadraticBounds fixedData = natural :=
  quadraticCoefficients_recovers

/-- Correct endpoint Laws and fixed data do not force the actual preservation equations. -/
theorem doublingPoint_not_kills_ideal :
    ¬ movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData ≤
      RingHom.ker doublingPoint.toRingHom := by
  intro h
  have preserves := ((movingChangeIdeal_le_ker_iff_semantics validEquations validEquations
    quadraticBounds quadraticBounds fixedData doublingPoint).1 h).2.2.1
  dsimp only [doublingPoint] at preserves
  erw [Equiv.apply_symm_apply, doubling_source, doubling_target] at preserves
  exact doublingRawPoint_not_preserves preserves

end SHIGURE.PolynomialRealizations.MovingIdealBasicExamples
