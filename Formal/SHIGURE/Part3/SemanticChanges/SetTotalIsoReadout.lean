import Formal.SHIGURE.Part3.SemanticChanges.SetTotalIsoExamples
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery

/-! # Actual total comparisons retain empty sorts and empty carriers

The independently specified primitive-free models impose no inhabitation
condition on sorts or carriers. The generic constructor therefore applies
to both boundaries, including a nonidentity base comparison with empty
carriers. Later classification readouts use these same original inputs.
-/
universe u
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory

/-- All actual Part I total models have the same independent endpoint-isomorphism classification. -/
def totalModelEndpointIsoEquiv (X Y : TotalModel.{u}) :
    TotalEndpointIso setTheorySemantics X Y ≃ (X ≅ Y) :=
  totalEndpointIsoEquiv setTheorySemantics X Y

/-- The generic independent data are literally a theory iso and an actual model iso to its pullback. -/
def totalModelComponentDataEquiv (X Y : TotalModel.{u}) :
    (Σ e : X.base ≅ Y.base, X.fiber ≅ (Theory.modelPullback e.hom).obj Y.fiber) ≃
      TotalEndpointIso setTheorySemantics X Y where
  toFun d := ⟨d.1, d.2⟩
  invFun d := ⟨d.theoryIso, d.stateIso⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

/-- Independent actual theory and model isomorphisms classify all actual TotalModel isomorphisms. -/
def totalModelComponentIsoEquiv (X Y : TotalModel.{u}) :
    (Σ e : X.base ≅ Y.base, X.fiber ≅ (Theory.modelPullback e.hom).obj Y.fiber) ≃ (X ≅ Y) :=
  (totalModelComponentDataEquiv X Y).trans (totalModelEndpointIsoEquiv X Y)

/-- Reverse classification retains the whole recovered original theory and actual model comparison. -/
theorem totalModelComponentIsoEquiv_symm (X Y : TotalModel.{u}) (e : X ≅ Y) :
    (totalModelComponentIsoEquiv X Y).symm e =
      ⟨(TotalEndpointIso.ofIso e).theoryIso, (TotalEndpointIso.ofIso e).stateIso⟩ := rfl

/-- An actual total-model arrow is invertible exactly when both its original components are. -/
theorem totalModel_isIso_iff {X Y : TotalModel.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsIso (TotalModel.theory f) ∧ IsIso (TotalModel.state f) :=
  total_isIso_iff setTheorySemantics f

end SHIGURE.SemanticChanges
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
