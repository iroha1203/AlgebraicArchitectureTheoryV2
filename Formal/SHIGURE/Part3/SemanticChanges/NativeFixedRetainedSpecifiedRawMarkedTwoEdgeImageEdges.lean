import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgePath

/-! # Read both original θ maps in the supported coefficient chain -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory

/-- Compute the image of any ordered edge in a two-simplex to read the two original maps after
transport in Theorem 7.7. -/
private theorem imageEdges {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : ChangeNerveGroupoid C 2) (i j : Fin 3) (h : i ≤ j) :
    changeNerveEdge ((changeNerveMap F 2).obj X) i j h = F.map (changeNerveEdge X i j h) := rfl

/-- Neither coefficient edge is selected independently of its original arrow. -/
theorem coefficientChain_adjacent :
    changeNerveEdge ((changeNerveMap actualCoefficient 2).obj originalChain) 0 1 (by decide) =
        actualCoefficient.map (sourceEdge 3) ∧
      changeNerveEdge ((changeNerveMap actualCoefficient 2).obj originalChain) 1 2 (by decide) =
        actualCoefficient.map (sourceEdge 5) := by
  exact ⟨(imageEdges actualCoefficient originalChain 0 1 (by decide)).trans
      (congrArg actualCoefficient.map originalChain_adjacent.1),
    (imageEdges actualCoefficient originalChain 1 2 (by decide)).trans
      (congrArg actualCoefficient.map originalChain_adjacent.2)⟩

/-- The same comparison reads each adjacent arrow of the witnessed coefficient path. -/
theorem coefficientPath_adjacent_comparison (i j : Fin 3) (h : i ≤ j) :
    type_of% (changeNerveEdge_comparison coefficientPath_read.hom i j h) :=
  changeNerveEdge_comparison coefficientPath_read.hom i j h

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
