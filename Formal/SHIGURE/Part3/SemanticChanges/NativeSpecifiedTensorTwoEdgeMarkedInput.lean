import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeComparisonObservation
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationModels

/-! # A nonzero original unary input in the specified coefficient comparison

The marked input is the pure tensor of one on the original free sort. It
lies in both the original relation and partial domain. Its image under the
composite coefficient map supplies the corresponding mark on both actual
middle models via the original specified comparison isomorphism.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory TensorRealization
open scoped TensorProduct

/-- The pure tensor of one on the free sort carrying the relation and partial operation. -/
noncomputable def originalOne :
    InputTensor ℤ (model scalars).obj.carrier [some true] :=
  PiTensorProduct.tprod ℤ (fun _ => (1 : ℤ))

/-- The marked original pure input lies in the actual specified domain. -/
noncomputable def originalDomainOne : (model scalars).obj.dom () :=
  ⟨originalOne, Submodule.mem_top⟩

/-- Both original primitives apply to a nonzero input, and its original partial value is zero. -/
theorem original_one_read :
    originalOne ≠ 0 ∧ originalOne ∈ (model scalars).obj.rel () ∧
      (model scalars).obj.partialValue () originalDomainOne = 0 := by
  refine ⟨?_, Submodule.mem_top, rfl⟩
  intro hz
  let read := singleArgumentEquiv (model scalars).obj.carrier (some true)
  have readOne : read originalOne = (1 : ℤ) :=
    singleArgumentEquiv_tprod (model scalars).obj.carrier (some true) (fun _ => (1 : ℤ))
  exact (by decide : (1 : ℤ) ≠ 0) (readOne.symm.trans ((congrArg read hz).trans (map_zero read)))

/-- The directly extended original mark is in the specified domain of the actual middle model. -/
noncomputable def directDomainOne : middleDirect.obj.dom () := by
  letI : Algebra scalars twoScalars := (toFour ≫ fourToTwo).hom.toRingHom.toAlgebra
  letI : Module scalars twoScalars := Algebra.toModule
  let d := (1 : twoScalars) ⊗ₜ[scalars] originalDomainOne
  exact ⟨extendDomainMap twoScalars ((model scalars).obj.dom ()).subtype d, ⟨d, rfl⟩⟩

/-- The original relation carries the same pure input through the composite coefficient change. -/
theorem direct_domain_one_relation :
    directDomainOne.val ∈ middleDirect.obj.rel () := by
  letI : Algebra scalars twoScalars := (toFour ≫ fourToTwo).hom.toRingHom.toAlgebra
  letI : Module scalars twoScalars := Algebra.toModule
  let x : (model scalars).obj.rel () := ⟨originalOne, Submodule.mem_top⟩
  refine ⟨(1 : twoScalars) ⊗ₜ[scalars] x, ?_⟩
  change extendDomainMap twoScalars ((model scalars).obj.rel ()).subtype
      ((1 : twoScalars) ⊗ₜ[scalars] x) =
    extendDomainMap twoScalars ((model scalars).obj.dom ()).subtype
      ((1 : twoScalars) ⊗ₜ[scalars] originalDomainOne)
  rfl

/-- The directly extended coefficient mark still has the original partial value. -/
theorem direct_domain_one_read : middleDirect.obj.partialValue () directDomainOne = 0 := by
  letI : Algebra scalars twoScalars := (toFour ≫ fourToTwo).hom.toRingHom.toAlgebra
  letI : Module scalars twoScalars := Algebra.toModule
  have eval := extendTypedPartial_apply (R := twoScalars) ((model scalars).obj.dom ()).subtype
    ((model scalars).obj.partialValue ()) ((model scalars).property.1 ())
    ((1 : twoScalars) ⊗ₜ[scalars] originalDomainOne)
  refine eval.trans ?_
  rw [LinearMap.baseChange_tmul]
  change (1 : twoScalars) ⊗ₜ[scalars] (0 : scalars) = 0
  simp only [TensorProduct.tmul_zero]

/-- The marked original input remains nonzero in the actual directly extended model. -/
theorem direct_domain_one_ne_zero : directDomainOne.val ≠ 0 := by
  letI : Algebra scalars twoScalars := (toFour ≫ fourToTwo).hom.toRingHom.toAlgebra
  letI : Module scalars twoScalars := Algebra.toModule
  let read := singleArgumentEquiv middleDirect.obj.carrier (some true)
  let coord : middleDirect.obj.carrier (some true) ≃ₗ[twoScalars] twoScalars :=
    extendScalarSort (k := scalars) twoScalars
  let factors (i : TensorPosition [(some true : Option Bool)]) : middleDirect.obj.carrier i.1 :=
    (1 : twoScalars) ⊗ₜ[scalars] (1 : scalars)
  have pure : directDomainOne.val = PiTensorProduct.tprod twoScalars factors := by
    change inputTensorBaseChange scalars (model scalars).obj.carrier twoScalars [some true]
      (((model scalars).obj.dom ()).subtype.baseChange twoScalars
        ((1 : twoScalars) ⊗ₜ[scalars] originalDomainOne)) = _
    rw [LinearMap.baseChange_tmul]
    exact inputTensorBaseChange_unit_tprod scalars (model scalars).obj.carrier twoScalars [some true]
      (fun _ => (1 : scalars))
  have readOne : coord (read directDomainOne.val) = 1 := calc
    _ = coord (read (PiTensorProduct.tprod twoScalars factors)) :=
      congrArg (fun t => coord (read t)) pure
    _ = coord (factors ⟨some true, .here⟩) :=
      congrArg coord (singleArgumentEquiv_tprod middleDirect.obj.carrier (some true) factors)
    _ = 1 := by
      change extendScalarSort (k := scalars) twoScalars
        ((1 : twoScalars) ⊗ₜ[scalars] (1 : scalars)) = 1
      rw [extendScalarSort_tmul]
      change (toFour ≫ fourToTwo).hom (1 : scalars) * (1 : twoScalars) = 1
      exact (congrArg (fun x : twoScalars => x * 1) (map_one (toFour ≫ fourToTwo).hom)).trans
        (one_mul (1 : twoScalars))
  intro hz
  rw [hz, map_zero, map_zero] at readOne
  exact zero_ne_one readOne

/-- The actual middle coefficient state is an isomorphism of entire specified models. -/
noncomputable def middleComparisonIso : middleStepwise ≅ middleDirect :=
  ((mixedCoefficientFamily theories).coefficientComposition toFour fourToTwo
    (originalAmbientChain.of.obj 1).base).app (originalAmbientChain.of.obj 1).fiber

/-- The forward map of the marked comparison is the original native middle state. -/
theorem middle_comparison_iso_hom : middleComparisonIso.hom = middleComparison :=
  rfl

/-- An isomorphism of original specified models induces an injective unary input map. -/
private theorem unary_input_injective {R : CommAlgCat.{0} ℤ} {A B : Models theory R} (e : A ≅ B) :
    Function.Injective (TensorDomainStructure.inputMap (TensorDomainStructure.forgetHom e.hom.hom)
      [some true]) :=
  (PiTensorProduct.congr (fun i : TensorPosition [(some true : Option Bool)] =>
    (((modelProperty theory R).ι ⋙
      NativeTensorObservation.diagramCarrierAt i.1).mapIso e).toLinearEquiv)).injective

/-- The actual middle specified isomorphism takes the nonzero direct mark to a legal
stepwise input with the same partial value and relation membership. -/
theorem stepwise_domain_one_read :
    ∃ x : middleStepwise.obj.dom (), x.val ≠ 0 ∧ x.val ∈ middleStepwise.obj.rel () ∧
      middleStepwise.obj.partialValue () x = 0 ∧
      x.val = TensorDomainStructure.inputMap
        (TensorDomainStructure.forgetHom middleComparisonIso.inv.hom) [some true] directDomainOne.val := by
  let e := middleComparisonIso.symm
  let F := TensorDomainStructure.forgetHom e.hom.hom
  obtain ⟨d, hd, hv⟩ := TensorDomainStructure.dom_factor e.hom.hom ()
  obtain ⟨r, hr⟩ := TensorDomainStructure.rel_factor e.hom.hom ()
  let y : middleDirect.obj.rel () := ⟨directDomainOne.val, direct_domain_one_relation⟩
  have dh : (d directDomainOne).val =
      TensorDomainStructure.inputMap F [some true] directDomainOne.val :=
    DFunLike.congr_fun hd directDomainOne
  have rh : (r y).val = TensorDomainStructure.inputMap F [some true] directDomainOne.val :=
    DFunLike.congr_fun hr y
  refine ⟨d directDomainOne, ?_, ?_, ?_, dh⟩
  · intro hz
    apply direct_domain_one_ne_zero
    apply unary_input_injective e
    exact dh.symm.trans (hz.trans (map_zero _).symm)
  · exact (rh.trans dh.symm) ▸ (r y).property
  · have val : middleStepwise.obj.partialValue () (d directDomainOne) =
        F.onSort (some true) (middleDirect.obj.partialValue () directDomainOne) :=
      DFunLike.congr_fun hv directDomainOne
    rw [val, direct_domain_one_read, map_zero]

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
