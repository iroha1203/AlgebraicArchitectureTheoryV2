import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeComposition
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeChain
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeCoefficients

/-! # The original coefficient composition compares the whole original tensor chain -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- Work in the actual native total category after including each fixed arrow. -/
noncomputable abbrev OriginalTotal (R : CommAlgCat.{0} ℤ) :=
  TotalCategory (mixedSemantics theories.{0} R)

/-- The same entire fixed chain viewed in its original native total category. -/
noncomputable def originalWholeChain : ChangeNerveGroupoid (OriginalTotal scalars) 2 :=
  (changeNerveMap (Functor.Fiber.fiberInclusion : TwoEdgeFixedTotal ⥤ OriginalTotal scalars) 2).obj
    originalChain

/-- The actual ambient first coefficient action. -/
noncomputable abbrev firstChange : OriginalTotal scalars ⥤ OriginalTotal modFourScalars :=
  mixedTotalCoefficientChange theories modFour

/-- The actual ambient second coefficient action. -/
noncomputable abbrev secondChange : OriginalTotal modFourScalars ⥤ OriginalTotal modTwoScalars :=
  mixedTotalCoefficientChange theories modFourToTwo

/-- The actual ambient direct action along the composite quotient. -/
noncomputable abbrev directChange : OriginalTotal scalars ⥤ OriginalTotal modTwoScalars :=
  mixedTotalCoefficientChange theories (modFour ≫ modFourToTwo)

/-- The existing native total coefficient compositor at the concrete reductions. -/
noncomputable def wholeComposition :
    type_of% (mixedTotalCoefficientComposition theories.{0} modFour modFourToTwo) :=
  mixedTotalCoefficientComposition theories.{0} modFour modFourToTwo

/-- The coefficient compositor gives a comparison of the two whole chain images. -/
noncomputable def chainComparison :
    (changeNerveMap (firstChange ⋙ secondChange) 2).obj originalWholeChain ≅
      (changeNerveMap directChange 2).obj originalWholeChain :=
  (changeNerveMapIso wholeComposition 2).app originalWholeChain

/-- The same total comparison commutes with both ordinary arrows and their long composite. -/
theorem chainComparison_edge (i j : Fin 3) (h : i ≤ j) :
    changeNerveEdge ((changeNerveMap (firstChange ⋙ secondChange) 2).obj originalWholeChain) i j h ≫
        (chainComparison.hom.iso.app j).hom =
      (chainComparison.hom.iso.app i).hom ≫
        changeNerveEdge ((changeNerveMap directChange 2).obj originalWholeChain) i j h :=
  changeNerveEdge_comparison chainComparison.hom i j h

/-- The displayed middle vertex is the original whole model. -/
theorem originalWholeChain_middle : originalWholeChain.of.obj 1 = object.val :=
  congrArg (Functor.Fiber.fiberInclusion : TwoEdgeFixedTotal ⥤ OriginalTotal scalars).obj
    originalChain_middle

/-- The component is the inclusion of the original coefficient composition's native model map. -/
theorem wholeComposition_hom (X : OriginalTotal scalars) :
    type_of% (mixedTotalCoefficientComposition_hom theories.{0} modFour modFourToTwo X) :=
  mixedTotalCoefficientComposition_hom theories.{0} modFour modFourToTwo X

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
