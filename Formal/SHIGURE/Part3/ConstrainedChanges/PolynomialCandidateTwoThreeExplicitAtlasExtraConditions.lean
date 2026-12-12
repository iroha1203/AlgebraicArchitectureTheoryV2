import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeExplicitAtlasUnit

/-! # Original extra conditions on the actual authored affine charts -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry MvPolynomial PolynomialRealizations.SheafPolynomialQuadraticExamples
open SemanticChanges SemanticChanges.CompletionCandidates
open AtlasExample (charts)

private abbrev edge : spec.shape.Edge := ⟨(), (), ()⟩
private abbrev diagonal : spec.Coordinate := .inr (.inl ⟨edge, .parameter, 0, 0⟩)

private def nonunitPolynomial (_ : Unit) : MvPolynomial spec.Coordinate ℤ :=
  X diagonal - 1

private def nonunitAtlas :
    ExplicitAffineAtlas (spec.withUnitFamily Unit nonunitPolynomial) charts :=
  (atlas false false).withUnitFamily Unit nonunitPolynomial

/-- The actual shared identity entry is a unit in each chart, providing
the additional semantic condition of Definition 8.5 on the original readout. -/
theorem authoredUnitAtlas_extraConditions (r : charts.I₀) :
    letI : Algebra ℤ (charts.X r) :=
      (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f r)).toAlgebra
    ((authoredUnitAtlas.core r).data).OriginalExtraConditions := by
  letI : Algebra ℤ (charts.X r) :=
    (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f r)).toAlgebra
  refine ⟨(fun i => nomatch i), ?_⟩
  intro i
  cases i
  change IsUnit (authoredUnitAtlas.chartUnitValue (T := integral) r ())
  rw [authoredUnitAtlas_value]
  exact isUnit_one

/-- Requiring the same shared entry minus one to be invertible fails on
the same D(3) chart. The given models and numerical arrays are identical. -/
theorem authoredAtlas_rejects_nonunitCondition :
    letI : Algebra ℤ (charts.X (1 : Fin 2)) :=
      (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f (1 : Fin 2))).toAlgebra
    ¬ ((nonunitAtlas.core (1 : Fin 2)).data).OriginalExtraConditions := by
  letI : Algebra ℤ (charts.X (1 : Fin 2)) :=
    (IndependentMarkedDiagram.extraTestScalarMap (T := integral) (charts.f (1 : Fin 2))).toAlgebra
  intro h
  have isUnitValue := h.unit ()
  change IsUnit (aeval ((nonunitAtlas.core (1 : Fin 2)).data).coordinates (X diagonal - 1)) at isUnitValue
  rw [map_sub, map_one, aeval_X] at isUnitValue
  have entry := (nonunitAtlas.core (1 : Fin 2)).shared edge .parameter
    (Set.mem_singleton _) (0 : Fin 1) (0 : Fin 1)
  change ((nonunitAtlas.core (1 : Fin 2)).data).matrices edge .parameter
    (0 : Fin 1) (0 : Fin 1) = 1 at entry
  change IsUnit (((nonunitAtlas.core (1 : Fin 2)).data).matrices edge .parameter
    (0 : Fin 1) (0 : Fin 1) - 1) at isUnitValue
  rw [entry, sub_self] at isUnitValue
  have bad := isUnitValue.val_inv_mul
  rw [mul_zero] at bad
  change (0 : Localization.Away (3 : ℤ)) = 1 at bad
  have injective := IsLocalization.injective (Localization.Away (3 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show (3 : ℤ) ≠ 0 by decide))
  exact (show (0 : ℤ) ≠ 1 by decide) (injective (by simpa only [map_zero, map_one] using bad))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
