import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonEndpoints
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonOperations
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonBasicExamples

/-! # Full equivalence recovery for independent original comparisons

The nonidentity original comparison enters the whole explicit equivalence.
Both primitive and actual maps, and the whole independent component sum,
survive its unit/counit round trips. Original empty models use the same API.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveTotalComparisonExamples

open CategoryTheory PrimitiveTotalComparisonBasicExamples SetTotalIsoExamples SetTotalIsoReadout

/-- The actual comparison comes from the independent original primitive input. -/
def actualComparison : falseObject.toCore ⟶ trueObject.toCore :=
  primitiveTotalComparisonFunctor.map comparison

/-- The whole original primitive comparison survives the explicit unit transports. -/
theorem primitive_comparison_recovered :
    (primitiveTotalComparisonUnitIso.app falseObject).hom ≫
        primitiveTotalComparisonInverse.map actualComparison ≫
      (primitiveTotalComparisonUnitIso.app trueObject).inv = comparison :=
  primitiveTotalComparison_hom_roundtrip comparison

/-- Reverse extraction after the equivalence retains the four original isomorphisms. -/
theorem original_input_recovered :
    (PrimitiveTotalComparison.ofHom
      ((primitiveTotalComparisonUnitIso.app falseObject).hom ≫
          primitiveTotalComparisonInverse.map actualComparison ≫
        (primitiveTotalComparisonUnitIso.app trueObject).inv)).val = originalInput.val :=
  originalInput.equivalence_roundtrip_data

/-- The whole actual comparison survives the independent counit transports. -/
theorem actual_comparison_recovered :
    (primitiveTotalComparisonCounitIso.app falseObject.toCore).inv ≫
        primitiveTotalComparisonFunctor.map (primitiveTotalComparisonInverse.map actualComparison) ≫
      (primitiveTotalComparisonCounitIso.app trueObject.toCore).hom = actualComparison :=
  actualTotalComparison_hom_roundtrip actualComparison

/-- The original source-theory comparison remains genuinely nonidentity. -/
theorem actual_sourceTheory_nonidentity :
    actualComparison.iso.hom.left.base ≠ 𝟙 booleanTheory := theorySwap_nonidentity

/-- The original source and target state values both remain negation at all points. -/
theorem actual_original_values (s x : Bool) :
    (TotalModel.state actualComparison.iso.hom.left).hom.onSort s x = !x ∧
      (TotalModel.state actualComparison.iso.hom.right).hom.onSort s x = !x := ⟨rfl, rfl⟩

/-- Original-data composition with reversal recovers the full source identity datum. -/
theorem original_inverse_composition :
    originalInput.trans originalInput.symm = PrimitiveTotalComparison.refl falseObject :=
  PrimitiveTotalComparison.trans_symm originalInput

/-- The resulting source theory composite is the actual original identity map. -/
theorem original_inverse_sourceTheory :
    (originalInput.trans originalInput.symm).val.1.hom = 𝟙 booleanTheory := by
  rw [original_inverse_composition]
  exact PrimitiveTotalComparison.refl_sourceTheory falseObject

/-- The independently supplied empty-carrier primitive object enters the full groupoid. -/
def emptyCarrierObject : PrimitiveTotalComparisonGroupoid :=
  PrimitiveChangeArrowObjectExamples.emptyCarrierObject

/-- Original empty-carrier comparison data retain both nonidentity swaps independently. -/
def emptyCarrierInput : PrimitiveTotalComparison emptyCarrierObject emptyCarrierObject := by
  let d : SetTotalComparisonData emptyCarrierObject.sourceTotal emptyCarrierObject.targetTotal
      emptyCarrierObject.sourceTotal emptyCarrierObject.targetTotal :=
    ⟨theorySwap, theorySwap, emptyCarrierStateIso, emptyCarrierStateIso⟩
  refine ⟨d, (d.square_iff _ _).2 ?_⟩
  change emptyCarrierTotalIso.hom ≫ emptyCarrierObject.comparison =
    emptyCarrierObject.comparison ≫ emptyCarrierTotalIso.hom
  have h : emptyCarrierObject.comparison = emptyCarrierTotalIso.hom :=
    PrimitiveChangeQuotientEmptyExamples.emptyCarrier_swap_readout
  rw [h]

/-- The whole empty-carrier comparison also survives the equivalence round trip. -/
theorem emptyCarrier_comparison_recovered :
    PrimitiveTotalComparison.ofHom
      ((primitiveTotalComparisonUnitIso.app emptyCarrierObject).hom ≫
          primitiveTotalComparisonInverse.map
            (primitiveTotalComparisonFunctor.map emptyCarrierInput.toHom) ≫
        (primitiveTotalComparisonUnitIso.app emptyCarrierObject).inv) = emptyCarrierInput :=
  emptyCarrierInput.equivalence_roundtrip

/-- Empty carriers retain the independently specified nonidentity source theory data. -/
theorem emptyCarrier_sourceTheory :
    emptyCarrierInput.toHom.hom.iso.hom.left.base = theorySwap.hom := rfl

/-- The original empty-sort primitive object has no additional inhabitation premise. -/
def emptySortObject : PrimitiveTotalComparisonGroupoid :=
  PrimitiveChangeArrowObjectExamples.emptySortObject
    (Interpretation.identity (PrimitiveCarrierExamples.theory Empty))

/-- Original empty-sort input and its complete primitive quotient survive both object maps. -/
theorem emptySort_object_recovered :
    primitiveTotalComparisonInverse.obj (primitiveTotalComparisonFunctor.obj emptySortObject) =
      emptySortObject := primitiveTotalComparisonInverse_obj_forward emptySortObject

/-- The original empty-sort identity comparison also survives the full map round trip. -/
theorem emptySort_comparison_recovered :
    (primitiveTotalComparisonUnitIso.app emptySortObject).hom ≫
        primitiveTotalComparisonInverse.map
          (primitiveTotalComparisonFunctor.map (𝟙 emptySortObject)) ≫
      (primitiveTotalComparisonUnitIso.app emptySortObject).inv = 𝟙 emptySortObject :=
  primitiveTotalComparison_hom_roundtrip (𝟙 emptySortObject)

end SHIGURE.SemanticChanges.PrimitiveTotalComparisonExamples
