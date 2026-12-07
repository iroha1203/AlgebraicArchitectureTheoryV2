import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedSpecifiedTensorMergedObservationContext

/-! # Restrict the original fixed specified tensor models and their original arrow -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample

open CategoryTheory TensorRealization

namespace Retained

abbrev scalars := CommAlgCat.of ℚ ℚ

abbrev valueTheory : Presentation ℚ :=
  RawShared.presentation (k := ℚ) TensorTheory.TensorObservationExample.valueSignature

abbrev retainedValueSignature :=
  (RetainedPointwise.Specified.retainedContext (K := valueTheory) (P := sourceTheory)
    valueNames U).selected.signature

def names : Subsignature retainedValueSignature U.selected.signature :=
  RetainedPointwise.Specified.retainedNames (K := valueTheory) (P := sourceTheory) valueNames U

def data : TensorDomainStructure.Diagrams scalars retainedValueSignature :=
  RetainedPointwise.Specified.retainedData (K := valueTheory) (P := sourceTheory)
    valueNames U scalars valueData

private def restrict :
    FixedModels (P := sourceTheory) valueNames scalars valueData ⥤
      FixedModels (P := U.selected) names scalars data :=
  RetainedPointwise.Specified.retainedFixedModels (K := valueTheory) (P := sourceTheory)
    valueNames U scalars valueData

def retainedSource : FixedModels (P := U.selected) names scalars data :=
  restrict.obj sourceFixed

def pulled : FixedModels (P := U.selected) names scalars data :=
  restrict.obj targetFixed

def target : Models V.selected scalars :=
  (pullback V.inclusion scalars).obj targetModel

def horizontal : retainedSource ⟶ pulled :=
  restrict.map fixedMap

/-- The designated fixed value sort remains present after restricting the original vocabulary. -/
def valueSort : retainedValueSignature.SortType :=
  ⟨(), TensorTheory.OneReadContext.retainsSort (P := sourceTheory.totalTheory) true false⟩

theorem resultName : sourceReadNames.onSort
    (observationSignature.totalArity PUnit.unit).output = names.val.onSort valueSort := by
  symm
  change U.total.names.val.onSort ((RetainedPointwise.retainedNames
    (K := valueTheory.totalTheory) (P := sourceTheory.totalTheory)
    (TensorTheory.Specified.totalNames (K := valueTheory) (P := sourceTheory) valueNames)
    U.total).val.onSort valueSort) = false
  unfold RetainedPointwise.retainedNames
  simp only [TensorTheory.Context.namesOfLE_sort] <;> rfl

/-- Restricting the original specified pullback agrees with pulling the actual retained target back
along the restricted representative. -/
theorem originalPullback : pulled.val = (pullback selected scalars).obj target := by
  have arrow : (mergingProgram.comp U.inclusion).arrow = (V.inclusion.comp selected).arrow := by
    apply Quotient.sound
    refine ⟨?_, rfl, rfl⟩
    exact TensorTheory.RetainedPointwise.equivalent_of_programs _ _
      (TensorTheory.restrictedPrograms_square mergingProgram.program U.total V.total admissible.programs)
  have square : pullback mergingProgram scalars ⋙ pullback U.inclusion scalars =
      pullback V.inclusion scalars ⋙ pullback selected scalars := by
    rw [theory_composition, theory_composition]
    exact pullback_of_arrow_eq _ _ arrow scalars
  exact Functor.congr_obj square targetModel

end Retained

open Retained

/-- The retained diagram arrow is the native restriction of the same original H. -/
theorem merged_retained_native_H :
    horizontal.val = (pullback U.inclusion scalars).map mergingNative :=
  rfl

/-- The original retained partial domain and value map are read on the same retained H. -/
theorem merged_retained_partial_domain_and_value (p : U.selected.Partial) :
    ∃ d : retainedSource.val.obj.dom p →ₗ[ℚ] pulled.val.obj.dom p,
      (pulled.val.obj.dom p).subtype.comp d =
        (TensorDomainStructure.inputMap (TensorDomainStructure.forgetHom horizontal.val.hom)
          (U.selected.partialArity p).inputs).comp (retainedSource.val.obj.dom p).subtype ∧
      (pulled.val.obj.partialValue p).comp d =
        ((TensorDomainStructure.forgetHom horizontal.val.hom).onSort
          (U.selected.partialArity p).output).comp (retainedSource.val.obj.partialValue p) :=
  TensorDomainStructure.dom_factor horizontal.val.hom p

end SHIGURE.SemanticChanges.TensorTheory.Specified.MergedObservationExample
