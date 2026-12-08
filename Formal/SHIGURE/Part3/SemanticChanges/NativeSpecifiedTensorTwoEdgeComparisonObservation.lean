import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeComparison

/-! # The designated native observation at the middle vertex of the comparison -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate

open CategoryTheory TensorRealization

/-- The original designated nullary operation reads its value in the retained carrier. -/
noncomputable def originalRead (R : CommAlgCat.{0} ℤ) (A : Models theory R) : A.obj.carrier none :=
  A.obj.toTensorStructure.designated () rfl

/-- The actual specified model morphism commutes with the original designated operation. -/
private theorem originalRead_preserved (R : CommAlgCat.{0} ℤ) {A B : Models theory R}
    (h : A ⟶ B) :
    (h.hom.val none).hom (originalRead R A) = originalRead R B :=
  (TensorDomainStructure.forgetHom h.hom).preserves_designated () rfl

/-- The middle model after both native specified coefficient changes. -/
noncomputable def middleStepwise : Models theory twoScalars :=
  (coefficientChange theory fourToTwo).obj
    ((coefficientChange theory toFour).obj (originalAmbientChain.of.obj 1).fiber)

/-- The middle model after native specified coefficient change along the composite. -/
noncomputable def middleDirect : Models theory twoScalars :=
  (coefficientChange theory (toFour ≫ fourToTwo)).obj (originalAmbientChain.of.obj 1).fiber

/-- The original native state carried by the middle component of the coefficient compositor. -/
noncomputable def middleComparison : middleStepwise ⟶ middleDirect :=
  ((mixedCoefficientFamily theories).coefficientComposition toFour fourToTwo
    (originalAmbientChain.of.obj 1).base).hom.app (originalAmbientChain.of.obj 1).fiber

/-- The middle state is included in the actual chain comparison at the original index. -/
theorem tower_comparison_middle :
    type_of% (TotalModificationTransport.coefficientComposition_nerve_component
      (mixedCoefficientFamily theories) toFour fourToTwo 2 originalAmbientChain (1 : Fin 3)) :=
  TotalModificationTransport.coefficientComposition_nerve_component
    (mixedCoefficientFamily theories) toFour fourToTwo 2 originalAmbientChain (1 : Fin 3)

/-- The actual coefficient compositor sends the twice-extended read to the directly extended read. -/
theorem tower_comparison_middle_read :
    (middleComparison.hom.val none).hom (originalRead twoScalars middleStepwise) =
      originalRead twoScalars middleDirect :=
  originalRead_preserved twoScalars middleComparison

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate
