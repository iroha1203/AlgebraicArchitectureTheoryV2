import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeChain
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeFixedActions

/-! # Scalar extension of the entire original fixed Tensor chain -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory TensorRealization NativeGateExamples NativeFixedTotalGate

/-- Both original changes and their intermediate model after the two coefficient actions. -/
noncomputable def successiveFixedChain :=
  (changeNerveMap successiveFixedChange 2).obj originalChain

/-- Theorem 7.7 chain example. Apply direct scalar reduction to the degree-two nerve object to
supply the comparison target for successive reduction. -/
noncomputable def directFixedChain :=
  (changeNerveMap directFixedChange 2).obj originalChain

/-- Given an identified edge, read its functorial image in the transported degree-two chain of
Theorem 7.7. -/
private theorem mapEdge_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : ChangeNerveGroupoid C 2) (i j : Fin 3) (h : i ≤ j)
    {f : X.of.obj i ⟶ X.of.obj j} (origin : changeNerveEdge X i j h = f) :
    changeNerveEdge ((changeNerveMap F 2).obj X) i j h = F.map f :=
  (changeNerveMap_edge F X i j h).trans (congrArg (fun g => F.map g) origin)

/-- Apply the two adjacent edge identifications together to track the composable pair under
coefficient change in Theorem 7.7. -/
private theorem mapAdjacent_eq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X : ChangeNerveGroupoid C 2)
    {f : X.of.obj 0 ⟶ X.of.obj 1} {g : X.of.obj 1 ⟶ X.of.obj 2}
    (origin : changeNerveEdge X 0 1 (by decide) = f ∧ changeNerveEdge X 1 2 (by decide) = g) :
    changeNerveEdge ((changeNerveMap F 2).obj X) 0 1 (by decide) = F.map f ∧
    changeNerveEdge ((changeNerveMap F 2).obj X) 1 2 (by decide) = F.map g :=
  ⟨mapEdge_eq F X 0 1 (by decide) origin.1, mapEdge_eq F X 1 2 (by decide) origin.2⟩

/-- Successive fixed transport sends both whole original adjacent edges to their actual images. -/
theorem successiveFixedChain_adjacent :
    type_of% (mapAdjacent_eq successiveFixedChange originalChain originalChain_adjacent) :=
  mapAdjacent_eq successiveFixedChange originalChain originalChain_adjacent

/-- The successive long edge is the image of the composite of both original changes. -/
theorem successiveFixedChain_long :
    type_of% (mapEdge_eq successiveFixedChange originalChain 0 2 (by decide) originalChain_long) :=
  mapEdge_eq successiveFixedChange originalChain 0 2 (by decide) originalChain_long

/-- The direct long edge has the same original composite. -/
theorem directFixedChain_long :
    type_of% (mapEdge_eq directFixedChange originalChain 0 2 (by decide) originalChain_long) :=
  mapEdge_eq directFixedChange originalChain 0 2 (by decide) originalChain_long

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
