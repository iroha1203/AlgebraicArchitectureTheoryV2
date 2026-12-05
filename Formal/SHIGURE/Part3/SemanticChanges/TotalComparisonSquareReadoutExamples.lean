import Formal.SHIGURE.Part3.SemanticChanges.SetTotalComparisonIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquareBasicExamples
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonSquareEmptyExamples

/-! # Whole-input recovery for independent actual comparisons

The nonidentity original Bool comparisons and the original empty models enter
the full Arrow/Core equivalences. Their entire independent component data are
recovered, while the original noninvertible changes retain their carrier values.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TotalComparisonSquareReadoutExamples

open CategoryTheory SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The original four actual component isomorphisms, specified before any Arrow comparison. -/
def originalData : SetTotalComparisonData booleanTotal booleanTotal booleanTotal booleanTotal :=
  ⟨theorySwap, theorySwap, stateIso carrierNegation, stateIso carrierNegation⟩

/-- The independent literal input satisfies both original component equations. -/
def originalComparison : SetTotalComparison changeFalse changeTrue := by
  refine ⟨originalData, ?_⟩
  rcases positive_square with ⟨q, hq⟩
  exact ⟨q, (originalData.stateSquare_iff changeFalse changeTrue q).2 hq⟩

/-- The complete actual Arrow comparison is generated from the original input. -/
def actualIso : Arrow.mk changeFalse ≅ Arrow.mk changeTrue :=
  (setTotalComparisonArrowIsoEquiv changeFalse changeTrue) originalComparison

/-- Its source theory component is precisely the nonidentity original swap. -/
theorem actualIso_sourceTheory : actualIso.hom.left.base = theorySwap.hom := rfl

/-- Its target theory component is the other independently specified original swap. -/
theorem actualIso_targetTheory : actualIso.hom.right.base = theorySwap.hom := rfl

/-- Every original source-state value remains the specified Boolean negation. -/
theorem actualIso_sourceState (s x : Bool) :
    (TotalModel.state actualIso.hom.left).hom.onSort s x = !x := rfl

/-- Every original target-state value also remains its specified negation. -/
theorem actualIso_targetState (s x : Bool) :
    (TotalModel.state actualIso.hom.right).hom.onSort s x = !x := rfl

/-- The source change is still the original noninvertible constant-false state map. -/
theorem original_false_values (s x : Bool) :
    (TotalModel.state changeFalse).hom.onSort s x = false := rfl

/-- The target change remains independently constant true on all original inputs. -/
theorem original_true_values (s x : Bool) :
    (TotalModel.state changeTrue).hom.onSort s x = true := rfl

/-- Reverse extraction recovers the complete original comparison input. -/
theorem original_comparison_recovered :
    (setTotalComparisonArrowIsoEquiv changeFalse changeTrue).symm actualIso = originalComparison :=
  (setTotalComparisonArrowIsoEquiv changeFalse changeTrue).symm_apply_apply originalComparison

/-- Both theory isomorphisms and both entire original model isomorphisms are recovered. -/
theorem original_data_recovered :
    ((setTotalComparisonArrowIsoEquiv changeFalse changeTrue).symm actualIso).val = originalData :=
  congrArg Subtype.val original_comparison_recovered

/-- The same independent input yields an actual map of the full change groupoid. -/
def actualCoreHom : change TotalModel changeFalse ⟶ change TotalModel changeTrue :=
  (setTotalComparisonChangeHomEquiv changeFalse changeTrue) originalComparison

/-- The full Core map retains the whole original Arrow isomorphism. -/
theorem actualCoreHom_iso : actualCoreHom.iso = actualIso := rfl

/-- Reverse Core extraction also recovers the whole independent input. -/
theorem core_input_recovered :
    (setTotalComparisonChangeHomEquiv changeFalse changeTrue).symm actualCoreHom = originalComparison :=
  (setTotalComparisonChangeHomEquiv changeFalse changeTrue).symm_apply_apply originalComparison

/-- These given four endpoint data cannot compare constant false with itself. -/
theorem wrong_state_data :
    ¬ ∃ c : SetTotalComparison changeFalse changeFalse, c.val = originalData := by
  rintro ⟨c, hc⟩
  have hs := (SetTotalComparison.toRaw c).property
  change (SetTotalComparisonData.toRaw c.val).Square changeFalse changeFalse at hs
  rw [hc] at hs
  exact negative_state_square hs

/-- These same endpoint data independently fail when the theory equation changes. -/
theorem wrong_theory_data :
    ¬ ∃ c : SetTotalComparison changeIdentityTheory changeFalse, c.val = originalData := by
  rintro ⟨c, hc⟩
  have hs := (SetTotalComparison.toRaw c).property
  change (SetTotalComparisonData.toRaw c.val).Square changeIdentityTheory changeFalse at hs
  rw [hc] at hs
  exact negative_theory_square hs

open SetTotalIsoReadout TotalComparisonSquareEmptyExamples

/-- The original empty-carrier comparison is an input to the same actual classification. -/
def emptyCarrierInput : SetTotalComparison (𝟙 emptyCarrierTotal) (𝟙 emptyCarrierTotal) :=
  SetTotalComparison.ofRaw ⟨emptyCarrierComparison, emptyCarrier_square⟩

/-- The original empty-carrier data generate an actual Arrow comparison. -/
def emptyCarrierIso : Arrow.mk (𝟙 emptyCarrierTotal) ≅ Arrow.mk (𝟙 emptyCarrierTotal) :=
  (setTotalComparisonArrowIsoEquiv _ _) emptyCarrierInput

/-- The empty-carrier comparison still has the nonidentity original theory swap. -/
theorem emptyCarrierIso_sourceTheory : emptyCarrierIso.hom.left.base = theorySwap.hom := rfl

/-- Both directions retain the whole original empty-carrier comparison input. -/
theorem emptyCarrier_input_recovered :
    (setTotalComparisonArrowIsoEquiv _ _).symm emptyCarrierIso = emptyCarrierInput :=
  (setTotalComparisonArrowIsoEquiv _ _).symm_apply_apply emptyCarrierInput

/-- The original empty-sort comparison enters the same unrestricted actual classification. -/
def emptySortInput : SetTotalComparison (𝟙 emptySortTotal) (𝟙 emptySortTotal) :=
  SetTotalComparison.ofRaw ⟨emptySortComparison, emptySort_square⟩

/-- Empty-sort data generate a whole actual Arrow isomorphism. -/
def emptySortIso : Arrow.mk (𝟙 emptySortTotal) ≅ Arrow.mk (𝟙 emptySortTotal) :=
  (setTotalComparisonArrowIsoEquiv _ _) emptySortInput

/-- Reverse extraction retains the entire independent empty-sort input. -/
theorem emptySort_input_recovered :
    (setTotalComparisonArrowIsoEquiv _ _).symm emptySortIso = emptySortInput :=
  (setTotalComparisonArrowIsoEquiv _ _).symm_apply_apply emptySortInput

end SHIGURE.SemanticChanges.TotalComparisonSquareReadoutExamples
