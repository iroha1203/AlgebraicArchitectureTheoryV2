import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveFixedComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorMergedObservationExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples

/-! # Original tensor changes in the fixed-interpretation comparison groupoids -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

open CategoryTheory

/-- The strict endpoint fiber retains the original noninjective projection at the merged state sort. -/
theorem merged_strict_projection_not_injective :
    ¬ Function.Injective
      (((primitiveStrictEndpointEquivalence mergingProgram model mergedModel).inverse.obj
        (Discrete.mk mergingNative)).1.state.val true) := by
  rw [primitiveStrictEndpoint_inverse_onSort]
  intro injective
  have same : mergingNative.hom.onSort true (0, 0) = mergingNative.hom.onSort true (0, 1) := rfl
  have values := congrArg Prod.snd (injective same)
  exact zero_ne_one values

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

namespace SHIGURE.SemanticChanges.TensorTheory.NativeGateExamples

open CategoryTheory

private abbrev integralScalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ ℤ

private abbrev idProgram := Interpretation.identity theory

private def targetIdentification :
    model integralScalars ≅ (modelPullback idProgram integralScalars).obj (model integralScalars) :=
  eqToIso (Functor.congr_obj (modelPullback_identity theory integralScalars) (model integralScalars)).symm

private def strictObject (a : ℤ) :
    PrimitiveStrictEndpointFiber idProgram (model integralScalars) (model integralScalars) :=
  FixedPrimitiveChange.strictEndpointObject (PrimitiveModelMap.modelHomEquiv idProgram)
    (nativeMap integralScalars 0 a ≫ targetIdentification.hom)

/-- The strict fiber separates two original changes with different variable actions and the
same entire fixed reduct. -/
theorem distinct_variable_maps_no_strict_comparison : IsEmpty (strictObject 3 ⟶ strictObject 5) := by
  refine ⟨fun f => ?_⟩
  have same := FixedPrimitiveChange.strictEndpointHom_invariant
    (PrimitiveModelMap.modelHomEquiv (R := integralScalars) idProgram) f
  rw [strictObject, strictObject, FixedPrimitiveChange.strictEndpointHom_strictEndpointObject,
    FixedPrimitiveChange.strictEndpointHom_strictEndpointObject] at same
  have sameNative := (cancel_mono targetIdentification.hom).1 same
  have values := congrArg (fun h : model integralScalars ⟶ model integralScalars =>
    h.hom.onSort (some true) (1 : ℤ)) sameNative
  change (3 : ℤ) * 1 = 5 * 1 at values
  norm_num at values

end SHIGURE.SemanticChanges.TensorTheory.NativeGateExamples

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample

open CategoryTheory

/-- The actual merged-sort map, including its original partial-domain condition, is recovered
in full from the strict comparison fiber. -/
theorem merged_specified_strict_whole_map :
    let equivalence := primitiveStrictEndpointEquivalence mergingProgram sourceModel targetModel
    (equivalence.functor.obj (equivalence.inverse.obj (Discrete.mk mergingNative))).as = mergingNative :=
  FixedPrimitiveChange.strictEndpointHom_strictEndpointObject
    (PrimitiveModelMap.modelHomEquiv mergingProgram) mergingNative

end SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample
