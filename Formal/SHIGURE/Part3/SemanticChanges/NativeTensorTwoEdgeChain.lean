import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTwoEdgeData

/-! # The original degree-two tensor chain and its long edge -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate

open CategoryTheory
open NativeFixedTotalGate (scalars)

/-- Package two composable arrows of any category as a degree-two simplex for Theorem 7.7. -/
private def ofEdges {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : ChangeNerveGroupoid C 2 :=
  ⟨ComposableArrows.mk₂ f g⟩

/-- For two composable arrows, read their composite from the inner face of the simplex in Theorem
7.7. -/
private theorem ofEdges_long {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    changeNerveEdge (ofEdges f g) 0 2 (by decide) = f ≫ g := rfl

/-- Recover both given arrows from the outer faces to check the tensor chain in Theorem 7.7. -/
private theorem ofEdges_adjacent {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    changeNerveEdge (ofEdges f g) 0 1 (by decide) = f ∧
    changeNerveEdge (ofEdges f g) 1 2 (by decide) = g :=
  ⟨rfl, rfl⟩

/-- Identify the shared object of the given composable pair for the middle-vertex comparison in
Theorem 7.7. -/
private theorem ofEdges_middle {C : Type*} [Category C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (ofEdges f g).of.obj 1 = Y := rfl

/-- Theorem 7.7 tensor fixture. The two given fixed changes share a middle object, so they determine
a degree-two chain with a readable composite. -/
def originalChain : ChangeNerveGroupoid TwoEdgeFixedTotal 2 :=
  ofEdges positive secondEdge

/-- The long edge is the composite of the whole original arrows. -/
theorem originalChain_long :
    changeNerveEdge originalChain 0 2 (by decide) = positive ≫ secondEdge :=
  ofEdges_long positive secondEdge

/-- The adjacent arrows are both whole original fixed changes. -/
theorem originalChain_adjacent :
    changeNerveEdge originalChain 0 1 (by decide) = positive ∧
    changeNerveEdge originalChain 1 2 (by decide) = secondEdge :=
  ofEdges_adjacent positive secondEdge

/-- The middle point of the original chain is the original whole fixed object. -/
theorem originalChain_middle : originalChain.of.obj 1 = object :=
  ofEdges_middle positive secondEdge

/-- Work in the actual native total category after including each fixed arrow. -/
noncomputable abbrev OriginalTotal (R : CommAlgCat.{0} ℤ) :=
  TotalCategory (mixedSemantics theories.{0} R)

/-- The same entire fixed chain viewed in its original native total category. -/
noncomputable def originalWholeChain : ChangeNerveGroupoid (OriginalTotal scalars) 2 :=
  (changeNerveMap (Functor.Fiber.fiberInclusion : TwoEdgeFixedTotal ⥤ OriginalTotal scalars) 2).obj
    originalChain

end SHIGURE.SemanticChanges.TensorTheory.NativeFixedVariableGate
