import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorOneReadContext
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorObservationNames
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorMergedObservationExamples

/-! # Restrict the original merged-sort tensor change to its supported designated read -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

open CategoryTheory TensorRealization NativeTensorObservation

/-- Use the rational algebra for both ends of the retained tensor observation in Construction 7.5.
-/
private abbrev scalars := CommAlgCat.of ℚ ℚ

/-- Keep the source coordinate read indexed by true to test the observation equation of Construction
7.5 after restriction. -/
private abbrev U := OneReadContext.context theory true
/-- Keep the image of the coordinate read in the merged target to meet the support requirement of
Setup 7.1. -/
private abbrev V := OneReadContext.context mergedTheory true
/-- The original merged change supports the selected source and target reads. -/
private theorem admissible :
    Supported mergingProgram (OneReadContext.context theory true)
      (OneReadContext.context mergedTheory (mergedNames.onTotal true)) :=
  OneReadContext.supported mergingProgram mergedNames rfl true
/-- Restrict the merging program using the chosen read's support for the pullback in Theorem 7.6. -/
private abbrev selected := restrictedInterpretation mergingProgram U V admissible
/-- Use identity names on the restricted source signature to read the source observation of
Construction 7.5. -/
private abbrev a := SignatureNames.identity U.selected.signature
/-- Transport the designated read through the merged names to evaluate the target observation of
Construction 7.5. -/
private abbrev b := OneReadContext.names (P := theory) (Q := mergedTheory) mergedNames true

/-- Both actual retained contexts discard the original zero-read declaration. -/
theorem merged_retains_only_designated_read :
    Declaration.total false ∉ U.kept ∧ Declaration.total false ∉ V.kept :=
  ⟨OneReadContext.dropsOtherRead (P := theory) true false Bool.false_ne_true,
    OneReadContext.dropsOtherRead (P := mergedTheory) true false Bool.false_ne_true⟩

/-- Keeping the original zero read instead cannot support the original translation of the coordinate read. -/
theorem merged_target_without_original_read_unsupported :
    ¬ Supported mergingProgram U (OneReadContext.context mergedTheory false) :=
  OneReadContext.unsupported mergingProgram mergedNames rfl true false (show true ≠ false from Bool.false_ne_true.symm)

/-- Use the supported substitution and the source identity names to compare the translated read with
its target name in Construction 7.5. -/
private def selectedComparison :
    ComparisonWitness (selected.comp (namesInterpretation a a)) (namesInterpretation a b) := by
  apply Classical.choice
  apply RetainedPointwise.equivalent_of_programs
  change selected.toSubstitution.comp (Substitution.ofNames a) = Substitution.ofNames b
  rw [show selected.toSubstitution = Substitution.ofNames b from
    OneReadContext.restricted_substitution mergingProgram mergedNames rfl true]
  apply subst_ext_pointwise
    (i := (Substitution.ofNames (k := ℚ) b).comp (Substitution.ofNames a))
    (j := Substitution.ofNames (k := ℚ) b) rfl
  · intro o
    exact comp_names_inner_total (Substitution.ofNames (k := ℚ) b) a o
  · intro q
    exact nomatch q

/-- Extract the primitive value theory from the given source names to track the shared sort of
Construction 7.5. -/
private abbrev K : Presentation ℚ :=
  sharedPrimitiveTheory (P := theory) (K := valueSignature) valueNames
/-- Restrict the fixed value names along the source read context to locate the shared output in
Construction 7.5. -/
private abbrev n := RetainedPointwise.retainedNames (K := K) (P := theory) valueNames U
/-- Retain the rational structure on the selected value names to compare the two observation outputs
in Construction 7.5. -/
private abbrev data := RetainedPointwise.retainedData (K := K) (P := theory) valueNames U scalars valueData
/-- Use the retained fixed-model functor of Theorem 7.6 to restrict the source, pulled target and
merged map together. -/
private abbrev restrict := RetainedPointwise.retainedFixedModels (K := K) (P := theory) valueNames U scalars valueData
/-- Apply the chosen read restriction to the fixed source model to obtain the input carrier for
Construction 7.5. -/
private abbrev A := restrict.obj fixedModel
/-- Restrict the fixed pullback of the merged model to read the codomain of the retained map in
Theorem 7.6. -/
private abbrev X := restrict.obj mergedFixed
/-- Pull the merged model back along the target context inclusion before applying the restricted
translation in Theorem 7.6. -/
private abbrev B := (modelPullback V.inclusion scalars).obj mergedModel

/-- Use retention of the source sort indexed by false to exhibit the fixed result sort required by
Construction 7.5. -/
private abbrev r : (RetainedPointwise.retainedContext (K := K) (P := theory) valueNames U).selected.signature.SortType :=
  ⟨(), OneReadContext.retainsSort (P := theory) true false⟩

/-- Identify the selected read's output with the retained value name so Construction 7.5 compares
observations in one fixed carrier. -/
private theorem resultName : a.onSort (U.selected.signature.totalArity PUnit.unit).output = n.val.onSort r := by
  symm
  change U.names.val.onSort (n.val.onSort r) = false
  unfold n RetainedPointwise.retainedNames
  simp only [Context.namesOfLE_sort]
  rfl

/-- Apply the supported program square to the merged model to identify restriction of its pullback
with pullback of its restriction in Theorem 7.6. -/
private theorem originalPullback : X.val = (modelPullback selected scalars).obj B := by
  have square : modelPullback mergingProgram scalars ⋙ modelPullback U.inclusion scalars =
      modelPullback V.inclusion scalars ⋙ modelPullback selected scalars := by
    rw [modelPullback_comp, modelPullback_comp]
    exact modelPullback_eq _ _ (RetainedPointwise.equivalent_of_programs _ _
      (restrictedPrograms_square mergingProgram U V admissible)) scalars
  exact Functor.congr_obj square mergedModel

/-- The actual retained arrow is the restriction of the very same native horizontal map. -/
theorem merged_retained_native_H :
    (restrict.map mergingFixedMap).val = (modelPullback U.inclusion scalars).map mergingNative :=
  rfl

/-- The same original H preserves the actual selected coordinate read after both proper restrictions. -/
theorem merged_retained_observation_preserved
    (x : Input ((namesReduct a scalars).obj A.val) PUnit.unit) :
    transportedRead (observationNames_eq_of_pullback selected a b selectedComparison scalars originalPullback)
      PUnit.unit (fixedObservationOutput (data := data) n scalars X (r := r) resultName)
      (fun p => (((namesReduct a scalars).map (restrict.map mergingFixedMap).val).onSort p.1) (x p)) =
    totalRead ((namesReduct a scalars).obj A.val) PUnit.unit
      (fixedObservationOutput (data := data) n scalars A (r := r) resultName) x :=
  translatedObservationNames_map selected a b selectedComparison n scalars (B := B) originalPullback
    (restrict.map mergingFixedMap) PUnit.unit (r := r) resultName x

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample
