import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPrimitiveBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointStructures
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedReductDegenerateExamples

/-! # Zero-ring and zero-rank points of the full moving ambient

The same inverse point construction recovers actual natural models in both
degeneracies. Scalar reduction can identify the positive and negative free
candidates; no reflection under an arbitrary coefficient map is asserted.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.MovingPrimitiveDegenerateExamples

open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples

/-- The original full bounded array assembles the independent source natural model. -/
theorem identity_source : identityRawPoint.sourceStructure quadraticBounds quadraticBounds fixedData =
    natural := quadraticCoefficients_recovers

/-- Reduce the independently supplied entire free point, including its full H matrix. -/
def zeroRingRawPoint : MovingRawPoint quadraticBounds quadraticBounds fixedData (ZMod 1) :=
  identityRawPoint.map quadraticBounds quadraticBounds fixedData (algebraMap ℤ (ZMod 1))

/-- Its source structure is the original actual model's independent semantic base change. -/
theorem zeroRing_source :
    zeroRingRawPoint.sourceStructure quadraticBounds quadraticBounds fixedData =
      (model.baseChange (algebraMap ℤ (ZMod 1))).val := by
  rw [zeroRingRawPoint, MovingRawPoint.sourceStructure_map, identity_source]
  rfl

/-- Every zero-ring algebra sees the actual original model and its original Law. -/
theorem zeroRing_source_actual (U : Type) [CommRing U] [Algebra (ZMod 1) U] :
    (zeroRingRawPoint.sourceStructure quadraticBounds quadraticBounds fixedData).toStructure U =
      ((model.baseChange (algebraMap ℤ (ZMod 1))).evaluate U).obj := by
  rw [zeroRing_source]
  rfl

/-- Arbitrary scalar change need not reflect failure of the original preservation equations. -/
theorem zeroRing_doubling_eq_identity :
    doublingRawPoint.map quadraticBounds quadraticBounds fixedData (algebraMap ℤ (ZMod 1)) =
      zeroRingRawPoint := Subsingleton.elim _ _

/-- The full universal source, specialized at the inverse of this arbitrary raw point, is recovered. -/
theorem zeroRing_inverse_source :
    (movingUniversalSource quadraticBounds quadraticBounds fixedData).baseChange
      ((movingAmbientPointEquiv quadraticBounds quadraticBounds fixedData (ZMod 1)).symm
        zeroRingRawPoint).toRingHom =
      (model.baseChange (algebraMap ℤ (ZMod 1))).val := by
  rw [movingUniversalSource_specialize_inverse, zeroRing_source]

/-- Preserve the actual closed vocabulary while assigning every carrier rank zero. -/
def rankZeroData : MovingFixedData ℤ (Interpretation.identity theory)
    (fun _ => 0) (fun _ => 0) fixedSignature (fun _ => 0) where
  sourceNames := fixedNames
  targetNames := fixedNames
  data := DegenerateModelExamples.zeroRankNatural ℤ fixedSignature
  sourceRanks _ := rfl
  targetRanks _ := rfl
  sharedSorts _ := rfl

/-- All primitive names, including nullary zero, remain present with empty output coordinates. -/
def rankZeroRawPoint : MovingRawPoint quadraticBounds quadraticBounds rankZeroData ℤ :=
  ⟨fun _ => 0, fun _ => 0, ⟨fun _ j => Fin.elim0 j, fun _ _ j => Fin.elim0 j⟩⟩

/-- Bounded assembly in rank zero recovers an actual model of the unchanged written Law. -/
theorem rankZero_source :
    rankZeroRawPoint.sourceStructure quadraticBounds quadraticBounds rankZeroData =
      (FixedReductDegenerateExamples.rankZeroModel ℤ).val := by
  apply NaturalStructure.ext
  · funext f
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro U inst alg
    funext x j
    exact Fin.elim0 j.down
  · funext q
    apply ConstrainedChanges.PolynomialNaturalMaps.NaturalMap.ext
    intro U inst alg
    funext x j
    exact Fin.elim0 j.down

/-- The same full ambient-point inverse handles the case with no scalar output coordinates. -/
def rankZeroPoint : MovingPrimitiveRing ℤ (Interpretation.identity theory)
    (fun _ => 0) (fun _ => 0) quadraticBounds quadraticBounds rankZeroData.fixedSorts →ₐ[ℤ] ℤ :=
  (movingAmbientPointEquiv quadraticBounds quadraticBounds rankZeroData ℤ).symm rankZeroRawPoint

/-- Specialization retains the actual zero-rank model on every coefficient algebra. -/
theorem rankZero_inverse_source_actual (U : Type) [CommRing U] [Algebra ℤ U] :
    ((movingUniversalSource quadraticBounds quadraticBounds rankZeroData).baseChange
      rankZeroPoint.toRingHom).toStructure U =
      ((FixedReductDegenerateExamples.rankZeroModel ℤ).evaluate U).obj := by
  rw [rankZeroPoint, movingUniversalSource_specialize_inverse, rankZero_source]
  rfl

end SHIGURE.PolynomialRealizations.MovingPrimitiveDegenerateExamples
