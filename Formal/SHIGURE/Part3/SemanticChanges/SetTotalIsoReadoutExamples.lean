import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoReadout
import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples

/-! # Actual total comparisons with empty sorts and empty carriers

The primitive-free models test the endpoint classification with a nonidentity
theory comparison, empty carriers and a noninvertible state map.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.SetTotalIsoReadout
open CategoryTheory PrimitiveCarrierExamples PrimitiveHorizontalBasicExamples SetTotalIsoExamples

/-- An actual model with two sorts and empty carriers, without an inhabitation premise. -/
def emptyCarrierModel : Model booleanTheory :=
  ⟨{ carrier := fun _ => Empty
     total symbol := nomatch symbol
     relation symbol := nomatch symbol
     partialDomain symbol := nomatch symbol
     partialValue symbol := nomatch symbol
     quantity symbol := nomatch symbol }, fun symbol => nomatch symbol⟩

/-- The actual total object retains the independently supplied empty-carrier model. -/
abbrev emptyCarrierTotal : TotalModel := TotalModel.ofModel booleanTheory emptyCarrierModel

/-- Empty elimination constructs the actual state isomorphism along the nonidentity theory swap. -/
def emptyCarrierStateIso :
    emptyCarrierModel ≅ (Theory.modelPullback theorySwap.hom).obj emptyCarrierModel where
  hom := ObjectProperty.homMk {
    onSort := fun _ x => nomatch x
    total_comm := fun symbol => nomatch symbol
    relation_mem := fun symbol => nomatch symbol
    partial_mem := fun symbol => nomatch symbol
    partial_comm := fun symbol => nomatch symbol
    quantity_comm := fun symbol => nomatch symbol }
  inv := ObjectProperty.homMk {
    onSort := fun _ x => nomatch x
    total_comm := fun symbol => nomatch symbol
    relation_mem := fun symbol => nomatch symbol
    partial_mem := fun symbol => nomatch symbol
    partial_comm := fun symbol => nomatch symbol
    quantity_comm := fun symbol => nomatch symbol }
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    exact nomatch x
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    exact nomatch x

/-- The two original comparisons are inputs independently of their assembled total isomorphism. -/
def emptyCarrierData : TotalEndpointIso setTheorySemantics emptyCarrierTotal emptyCarrierTotal :=
  ⟨theorySwap, emptyCarrierStateIso⟩

/-- Nonidentity theory comparison remains allowed when every actual carrier is empty. -/
def emptyCarrierTotalIso : emptyCarrierTotal ≅ emptyCarrierTotal := emptyCarrierData.toIso

/-- The nonidentity theory component is retained exactly in the empty-carrier case. -/
theorem emptyCarrierTotalIso_base :
    TotalModel.theory emptyCarrierTotalIso.hom = theorySwap.hom := rfl

/-- The original empty-sort model is also an actual object of the total model category. -/
abbrev emptySortTotal : TotalModel := TotalModel.ofModel (theory Empty) (boolModel Empty)

/-- Identity pullback gives the state isomorphism of the independent empty-sort object. -/
def emptySortStateIso :
    boolModel Empty ≅ (Theory.modelPullback (𝟙 (theory Empty))).obj (boolModel Empty) :=
  eqToIso (congrArg (fun F : Model (theory Empty) ⥤ Model (theory Empty) =>
    F.obj (boolModel Empty)) (Theory.modelPullback_id (theory Empty))).symm

/-- Empty sorts require no additional category or model certificate in the generic input. -/
def emptySortData : TotalEndpointIso setTheorySemantics emptySortTotal emptySortTotal :=
  ⟨Iso.refl _, emptySortStateIso⟩

/-- The same actual total-isomorphism constructor applies to the empty-sort boundary. -/
def emptySortTotalIso : emptySortTotal ≅ emptySortTotal := emptySortData.toIso

/-- The nonidentity original theory comparison and whole original state iso are both recovered. -/
theorem positiveIso_roundtrip (e : Bool ≃ Bool) :
    TotalEndpointIso.ofIso (positiveIso e) = endpointData e :=
  TotalEndpointIso.ofIso_toIso (endpointData e)

/-- Actual-component classification recovers the independently specified original pair. -/
theorem positiveIso_component_readout (e : Bool ≃ Bool) :
    (totalModelComponentIsoEquiv booleanTotal booleanTotal).symm (positiveIso e) =
      ⟨theorySwap, stateIso e⟩ := by
  rw [totalModelComponentIsoEquiv_symm]
  change (totalModelComponentDataEquiv booleanTotal booleanTotal).symm
    (TotalEndpointIso.ofIso (positiveIso e)) = _
  rw [positiveIso_roundtrip]
  rfl

/-- The independent Mono-cancellation counterexample also detects failure in its actual state component. -/
theorem collapse_state_not_isIso : ¬ IsIso (TotalModel.state collapse) := by
  intro h
  apply collapse_not_isIso
  apply (totalModel_isIso_iff collapse).2
  refine ⟨?_, h⟩
  change IsIso theorySwap.hom
  infer_instance

/-- Classification recovers the whole original empty-carrier comparison as well. -/
theorem emptyCarrier_roundtrip : TotalEndpointIso.ofIso emptyCarrierTotalIso = emptyCarrierData :=
  TotalEndpointIso.ofIso_toIso emptyCarrierData

/-- Classification retains the empty-sort original data without a nonempty-base assumption. -/
theorem emptySort_roundtrip : TotalEndpointIso.ofIso emptySortTotalIso = emptySortData :=
  TotalEndpointIso.ofIso_toIso emptySortData

end SHIGURE.SemanticChanges.SetTotalIsoReadout
