import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgeSourceValue

/-! # The actual mod-two middle image retains the nonzero partial read -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory TensorRealization
open scoped TensorProduct

/-- The actual source middle vertex is directly acted on by the owning coefficient functor. -/
def coefficientMiddleModel : Specified.Models context.selected twoScalars :=
  (actualCoefficient.obj sourceVertex).obj.fiber.val

private abbrev nativeMiddleModel : Specified.Models context.selected twoScalars :=
  (Specified.coefficientChange context.selected fourToTwo).obj sourceModel.val

/-- Reading the actual coefficient image's fixed model gives the original specified scalar extension. -/
theorem coefficientMiddleModel_read : coefficientMiddleModel = nativeMiddleModel :=
  FixedRetained.nativeCoefficientAt_object chosen contexts sharedNames fourScalars
    (RawCompletion.complete fourScalars sourceData) fourToTwo index
    ((RawCompletion.originalToCompletedAt chosen contexts sharedNames fourScalars sourceData index).obj sourceModel)

private def imageMark : nativeMiddleModel.obj.dom selectedPartial := by
  letI : Algebra fourScalars twoScalars := fourToTwo.hom.toRingHom.toAlgebra
  letI : Module fourScalars twoScalars := Algebra.toModule
  let x := (1 : twoScalars) ⊗ₜ[fourScalars] retainedMark
  exact ⟨extendDomainMap twoScalars (sourceModel.val.obj.dom selectedPartial).subtype x, ⟨x, rfl⟩⟩

private theorem imageMark_read :
    nativeMiddleModel.obj.partialValue selectedPartial imageMark ≠ 0 := by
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
  intro zero
  let coord := extendScalarSort (k := fourScalars) twoScalars
  have stillOne := congrArg coord (value.symm.trans zero)
  rw [extendScalarSort_tmul, map_zero] at stillOne
  change fourToTwo.hom (1 : fourScalars) * (1 : twoScalars) = (0 : twoScalars) at stillOne
  have bad : (1 : twoScalars) = 0 := by simpa only [map_one, one_mul] using stillOne
  exact (show (1 : ZMod 2) ≠ 0 by decide) bad

/-- The original marked input, extended along the actual nonflat coefficient map,
has nonzero partial value at the image of the original middle vertex. -/
theorem coefficientMiddleModel_marked :
    ∃ x : coefficientMiddleModel.obj.dom selectedPartial,
      coefficientMiddleModel.obj.partialValue selectedPartial x ≠ 0 := by
  rw [coefficientMiddleModel_read]
  exact ⟨imageMark, imageMark_read⟩

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
