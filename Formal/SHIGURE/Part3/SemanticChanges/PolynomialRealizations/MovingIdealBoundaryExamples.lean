import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingIdealBasicExamples

/-! # Independent fixed equations and degenerate points of the combined ideal

The shifted actual model satisfies the original Laws and identity preservation,
but its nullary fixed generator evaluates to one. The full coefficient ideal
also admits the original zero-ring and rank-zero points, and their actual
source models are recovered on every coefficient algebra.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.MovingIdealBoundaryExamples

open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  MovingFixedMismatchExamples MovingPrimitiveDegenerateExamples MovingIdealBasicExamples

/-- The independently defined shifted model gives a full ambient algebra point. -/
def shiftedPoint : MovingPrimitiveRing ℤ (Interpretation.identity theory)
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds fixedData.fixedSorts →ₐ[ℤ] ℤ :=
  (movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ).symm shiftedRawPoint

/-- Every primitive coefficient and the full fixed matrix of the shifted point are recovered. -/
theorem shiftedPoint_recovers :
    movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData ℤ shiftedPoint =
      shiftedRawPoint := Equiv.apply_symm_apply _ _

/-- The actual source of the shifted raw point is its independently supplied natural structure. -/
theorem shifted_source :
    shiftedRawPoint.sourceStructure quadraticBounds quadraticBounds fixedData = shiftedNatural :=
  shiftedCoefficients_recovers

/-- The independent target is the same full shifted natural structure. -/
theorem shifted_target :
    shiftedRawPoint.targetStructure quadraticBounds quadraticBounds fixedData = shiftedNatural :=
  shiftedCoefficients_recovers

/-- Every original source Law coefficient vanishes at the shifted actual model. -/
theorem shiftedPoint_source_laws : ∀ v,
    shiftedPoint (movingSourceLawGenerator validEquations validEquations
      quadraticBounds quadraticBounds fixedData v) = 0 := by
  apply (movingSourceLawGenerator_zero_iff validEquations validEquations
    quadraticBounds quadraticBounds fixedData shiftedPoint).2
  dsimp only [shiftedPoint]
  erw [Equiv.apply_symm_apply, shifted_source]
  exact shiftedNatural_laws

/-- The separate target Law coefficient family vanishes as well. -/
theorem shiftedPoint_target_laws : ∀ v,
    shiftedPoint (movingTargetLawGenerator validEquations validEquations
      quadraticBounds quadraticBounds fixedData v) = 0 := by
  apply (movingTargetLawGenerator_zero_iff validEquations validEquations
    quadraticBounds quadraticBounds fixedData shiftedPoint).2
  dsimp only [shiftedPoint]
  erw [Equiv.apply_symm_apply, shifted_target]
  exact shiftedNatural_laws

/-- The full preservation family vanishes by actual identity preservation of shifted primitives. -/
theorem shiftedPoint_preservation : ∀ v,
    shiftedPoint (movingPreservationGenerator validEquations validEquations
      quadraticBounds quadraticBounds fixedData v) = 0 := by
  apply (movingPreservationGenerator_zero_iff validEquations validEquations
    quadraticBounds quadraticBounds fixedData shiftedPoint).2
  dsimp only [shiftedPoint]
  erw [Equiv.apply_symm_apply, shifted_source, shifted_target]
  exact shiftedRawPoint_preserves

/-- The nullary source fixed equation has the nonzero constant coefficient one. -/
theorem shiftedPoint_fixed_generator_one :
    shiftedPoint (movingSourceFixedGenerator validEquations validEquations
      quadraticBounds quadraticBounds fixedData (.inl ⟨(), 0, 0⟩)) = 1 := by
  have h := movingSourceFixedTotalGenerator_specialize validEquations validEquations
    quadraticBounds quadraticBounds fixedData shiftedPoint () 0 0
  dsimp only [shiftedPoint] at h
  erw [Equiv.apply_symm_apply, shifted_source, fixedData_baseChange_self] at h
  exact h.trans shifted_fixed_constant_coefficient

/-- Original Laws and identity preservation alone do not kill the entire combined ideal. -/
theorem shiftedPoint_not_kills_ideal :
    ¬ movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData ≤
      RingHom.ker shiftedPoint.toRingHom := by
  intro h
  have zero := ((movingChangeIdeal_le_ker_iff_coefficients validEquations validEquations
    quadraticBounds quadraticBounds fixedData shiftedPoint.toRingHom).1 h).2.2.2.1
      (.inl ⟨(), 0, 0⟩)
  change shiftedPoint (movingSourceFixedGenerator validEquations validEquations
    quadraticBounds quadraticBounds fixedData (.inl ⟨(), 0, 0⟩)) = 0 at zero
  rw [shiftedPoint_fixed_generator_one] at zero
  exact one_ne_zero zero

/-- The full scalar-reduced raw point has an ambient point over the zero ring. -/
def zeroRingPoint : MovingPrimitiveRing ℤ (Interpretation.identity theory)
    (fun _ => 1) (fun _ => 1) quadraticBounds quadraticBounds fixedData.fixedSorts →ₐ[ℤ] ZMod 1 :=
  (movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData (ZMod 1)).symm zeroRingRawPoint

/-- The ambient equivalence recovers the original entire scalar-reduced point. -/
theorem zeroRingPoint_recovers :
    movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData (ZMod 1) zeroRingPoint =
      zeroRingRawPoint := Equiv.apply_symm_apply _ _

/-- Subsingleton coefficients kill every element of the combined ideal. -/
theorem zeroRingPoint_kills_ideal :
    movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds fixedData ≤
      RingHom.ker zeroRingPoint.toRingHom := by
  intro p _
  show zeroRingPoint p = 0
  exact Subsingleton.elim _ _

/-- The zero-ring solution retains the independently base-changed actual source model. -/
theorem zeroRingPoint_source_actual (U : Type) [CommRing U] [Algebra (ZMod 1) U] :
    ((movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData (ZMod 1)
      zeroRingPoint).sourceStructure quadraticBounds quadraticBounds fixedData).toStructure U =
      ((model.baseChange (algebraMap ℤ (ZMod 1))).evaluate U).obj := by
  rw [zeroRingPoint_recovers]
  exact zeroRing_source_actual U

/-- All five coefficient families vanish when every output rank is zero. -/
theorem rankZeroPoint_kills_ideal :
    movingChangeIdeal validEquations validEquations quadraticBounds quadraticBounds rankZeroData ≤
      RingHom.ker rankZeroPoint.toRingHom := by
  apply (movingChangeIdeal_le_ker_iff_coefficients validEquations validEquations
    quadraticBounds quadraticBounds rankZeroData rankZeroPoint.toRingHom).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, j, ν⟩
    exact Fin.elim0 j
  · rintro ⟨a, j, ν⟩
    exact Fin.elim0 j
  · rintro (⟨f, j, ν⟩ | ⟨q, j, ν⟩)
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  · rintro (⟨f, j, ν⟩ | ⟨q, j, ν⟩)
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  · rintro (⟨f, j, ν⟩ | ⟨q, j, ν⟩)
    · exact Fin.elim0 j
    · exact Fin.elim0 j

/-- The zero-rank solution's universal source specializes to the original typed actual model. -/
theorem rankZeroPoint_source_actual (U : Type) [CommRing U] [Algebra ℤ U] :
    ((movingUniversalSource quadraticBounds quadraticBounds rankZeroData).baseChange
      rankZeroPoint.toRingHom).toStructure U =
      ((FixedReductDegenerateExamples.rankZeroModel ℤ).evaluate U).obj :=
  rankZero_inverse_source_actual U

end SHIGURE.PolynomialRealizations.MovingIdealBoundaryExamples
