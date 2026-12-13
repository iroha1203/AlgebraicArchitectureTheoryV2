import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgeSourceValue
import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointRecovery
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorFixedObservationModels

/-! # The actual mod-two middle image retains the nonzero partial read -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory Opposite TensorRealization
open scoped TensorProduct

/-! ## Recover the native model of the actual mapped middle vertex -/

/-- With equal indices and unique endomorphisms, remove identity pullback to compare the two middle
models in Theorem 7.7. -/
private def modelIsoAtIndex {F : TheorySemantics Index} {X Y : TotalCategory F}
    (e : X ≅ Y) (atSameIndex : X.base = Y.base) :
    cast (congrArg (fun i : Index => (F.obj ⟨op i⟩ : Type _)) atSameIndex) X.fiber ≅ Y.fiber := by
  rcases X with ⟨i, x⟩
  rcases Y with ⟨j, y⟩
  change i = j at atSameIndex
  cases atSameIndex
  have baseId : e.hom.base = 𝟙 i := Subsingleton.elim _ _
  let sameTarget :
      (F.map e.hom.base.op.toLoc).toFunctor.obj y =
        (F.map (𝟙 i).op.toLoc).toFunctor.obj y :=
    congrArg (fun f : i ⟶ i => (F.map f.op.toLoc).toFunctor.obj y) baseId
  exact (TotalEndpointIso.ofIso e).stateIso ≪≫ eqToIso sameTarget ≪≫
    (Cat.Hom.toNatIso (F.mapId ⟨op i⟩)).app y

/-- The actual middle vertex of the computed supported raw coefficient path. -/
abbrev actualPathMiddle :=
  ((changePathsToNerve targetSupport.FullSubcategory 2).obj coefficientPath).of.obj (1 : Fin 3)

/-- Uniqueness of the theory index permits evaluation of the transported middle vertex in the
original row of Theorem 7.7. -/
private theorem actualPathMiddleIndex : actualPathMiddle.obj.base = index :=
  Subsingleton.elim _ _

/-- Use the fixed datum transported from integers modulo four to integers modulo two for the target
fiber in Setting 7.1. -/
private abbrev targetData := RawCompletion.coefficientImage fourScalars fourToTwo sourceData

/-- Transport the actual middle fiber along the index equality to compare it with the coefficient
image in Theorem 7.7. -/
private def actualPathMiddleFixed :
    FixedRetained.Models chosen contexts sharedNames twoScalars targetData index :=
  cast (congrArg (FixedRetained.Models chosen contexts sharedNames twoScalars targetData)
    actualPathMiddleIndex) actualPathMiddle.obj.fiber

/-- The actual computed vertex's underlying specified model at the original index. -/
def actualPathMiddleModel : Specified.Models context.selected twoScalars :=
  actualPathMiddleFixed.val

/-- The original path comparison itself gives the isomorphism of its native middle models. -/
def actualPathMiddleModelComparison :
    actualPathMiddleModel ≅ (actualCoefficient.obj sourceVertex).obj.fiber.val :=
  (Functor.Fiber.fiberInclusion :
    FixedRetained.Models chosen contexts sharedNames twoScalars targetData index ⥤
      Specified.Models context.selected twoScalars).mapIso
    (modelIsoAtIndex (targetSupport.ι.mapIso coefficientPath_middle_read) actualPathMiddleIndex)

/-! ## Read the same extended mark in the actual middle model -/

/-- The actual source middle vertex is directly acted on by the owning coefficient functor. -/
def coefficientMiddleModel : Specified.Models context.selected twoScalars :=
  (actualCoefficient.obj sourceVertex).obj.fiber.val

/-- Extend the original selected source model modulo two to compute the native partial value for the
Setting 7.1 comparison. -/
private abbrev nativeMiddleModel : Specified.Models context.selected twoScalars :=
  (Specified.coefficientChange context.selected fourToTwo).obj sourceModel.val

/-- Reading the actual coefficient image's fixed model gives the original specified scalar extension. -/
theorem coefficientMiddleModel_read : coefficientMiddleModel = nativeMiddleModel :=
  FixedRetained.nativeCoefficientAt_object chosen contexts sharedNames fourScalars
    (RawCompletion.complete fourScalars sourceData) fourToTwo index
    ((RawCompletion.originalToCompletedAt chosen contexts sharedNames fourScalars sourceData index).obj sourceModel)

/-- Extend the retained input by tensoring with one and use its image witness to evaluate the
partial operation in Construction 7.5. -/
private def imageMark : nativeMiddleModel.obj.dom selectedPartial := by
  letI : Algebra fourScalars twoScalars := fourToTwo.hom.toRingHom.toAlgebra
  letI : Module fourScalars twoScalars := Algebra.toModule
  let x := (1 : twoScalars) ⊗ₜ[fourScalars] retainedMark
  exact ⟨extendDomainMap twoScalars (sourceModel.val.obj.dom selectedPartial).subtype x, ⟨x, rfl⟩⟩

/-- Select the output sort of the retained partial operation to read its transported value in
Construction 7.5. -/
private abbrev markedResultSort := (context.selected.partialArity selectedPartial).output

/-- Use the scalar extension equivalence for the output carrier to express the marked result modulo
two in Setting 7.1. -/
private def nativeMarkedCoordinate :
    nativeMiddleModel.obj.carrier markedResultSort ≃ₗ[twoScalars] twoScalars := by
  letI : Algebra fourScalars twoScalars := fourToTwo.hom.toRingHom.toAlgebra
  letI : Module fourScalars twoScalars := Algebra.toModule
  exact extendScalarSort (k := fourScalars) twoScalars

/-- Apply the typed partial extension formula to the retained unit input to verify that its image
still reads one in Setting 7.1. -/
private theorem imageMark_read :
    nativeMarkedCoordinate (nativeMiddleModel.obj.partialValue selectedPartial imageMark) = 1 := by
  letI : Algebra fourScalars twoScalars := fourToTwo.hom.toRingHom.toAlgebra
  letI : Module fourScalars twoScalars := Algebra.toModule
  have read := extendTypedPartial_apply (R := twoScalars)
    (sourceModel.val.obj.dom selectedPartial).subtype (sourceModel.val.obj.partialValue selectedPartial)
    (sourceModel.val.property.1 selectedPartial) ((1 : twoScalars) ⊗ₜ[fourScalars] retainedMark)
  have value :
      nativeMiddleModel.obj.partialValue selectedPartial imageMark =
        (1 : twoScalars) ⊗ₜ[fourScalars] (1 : fourScalars) := by
    refine read.trans ?_
    rw [LinearMap.baseChange_tmul, retainedMark_read]
  rw [value]
  change extendScalarSort (k := fourScalars) twoScalars
    ((1 : twoScalars) ⊗ₜ[fourScalars] (1 : fourScalars)) = 1
  rw [extendScalarSort_tmul]
  change fourToTwo.hom (1 : fourScalars) * (1 : twoScalars) = 1
  rw [map_one, one_mul]

/-- Combine the middle vertex comparison with the native model equality to transfer the marked input
back to the path of Theorem 7.7. -/
private def middleRead : actualPathMiddleModel ≅ nativeMiddleModel :=
  actualPathMiddleModelComparison ≪≫ eqToIso coefficientMiddleModel_read

/-- Evaluate model comparisons on the output carrier to transfer the native coordinate to the middle
vertex in Theorem 7.7. -/
private abbrev carrierRead :=
  (modelProperty context.selected twoScalars).ι ⋙ NativeTensorObservation.diagramCarrierAt markedResultSort

/-- Carry the exact coefficient extension of the original mark back to the actual path
middle using the inverse of its evaluated middle comparison. -/
def coefficientPathMiddleMark : actualPathMiddleModel.obj.dom selectedPartial :=
  (Classical.choose (TensorDomainStructure.dom_factor middleRead.inv.hom selectedPartial)) imageMark

/-- The marked element is the image of the same extended input under the inverse middle map. -/
theorem coefficientPathMiddleMark_input :
    coefficientPathMiddleMark.val =
      TensorDomainStructure.inputMap (TensorDomainStructure.forgetHom middleRead.inv.hom)
        (context.selected.partialArity selectedPartial).inputs imageMark.val :=
  DFunLike.congr_fun (Classical.choose_spec
    (TensorDomainStructure.dom_factor middleRead.inv.hom selectedPartial)).1 imageMark

/-- The original coefficient coordinate, read using the actual path middle comparison. -/
def coefficientPathMiddleCoordinate :
    actualPathMiddleModel.obj.carrier markedResultSort ≃ₗ[twoScalars] twoScalars :=
  (carrierRead.mapIso middleRead).toLinearEquiv.trans nativeMarkedCoordinate

/-- The original marked partial has value one at the evaluated middle of the computed path. -/
theorem coefficientPathMiddleMark_read :
    coefficientPathMiddleCoordinate
      (actualPathMiddleModel.obj.partialValue selectedPartial coefficientPathMiddleMark) = 1 := by
  let carrier := (carrierRead.mapIso middleRead).toLinearEquiv
  have read :
      actualPathMiddleModel.obj.partialValue selectedPartial coefficientPathMiddleMark =
        carrier.symm (nativeMiddleModel.obj.partialValue selectedPartial imageMark) :=
    DFunLike.congr_fun (Classical.choose_spec
      (TensorDomainStructure.dom_factor middleRead.inv.hom selectedPartial)).2 imageMark
  rw [read]
  change nativeMarkedCoordinate
    (carrier (carrier.symm (nativeMiddleModel.obj.partialValue selectedPartial imageMark))) = 1
  rw [LinearEquiv.apply_symm_apply]
  exact imageMark_read

/-- The value is nonzero in the actual middle model of the supported coefficient path. -/
theorem coefficientPathMiddleMark_ne_zero :
    actualPathMiddleModel.obj.partialValue selectedPartial coefficientPathMiddleMark ≠ 0 := by
  intro zero
  have bad : (1 : twoScalars) = 0 := coefficientPathMiddleMark_read.symm.trans
    ((congrArg coefficientPathMiddleCoordinate zero).trans (map_zero coefficientPathMiddleCoordinate))
  exact (show (1 : ZMod 2) ≠ 0 by decide) bad

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
