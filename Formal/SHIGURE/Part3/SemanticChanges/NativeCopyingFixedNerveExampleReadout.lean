import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNerveExample

/-! # The actual long arrow of the two fixed Copying edges -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples

open AlgebraicGeometry CategoryTheory Opposite CopyingTheory
open NativeCopyingTotalConsumers CopyingTheory.FixedExamples
open PrimitiveComparisonExamples CopyingPrimitiveExamples CopyingFixedChosenComparisonFixture

/-- For two composable arrows, compute the long edge of their standard simplex to identify the inner
face in Theorem 7.7. -/
private theorem mk₂_longEdge {C : Type*} [Category* C] {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) :
    (show A ⟶ E from changeNerveEdge (⟨ComposableArrows.mk₂ f g⟩ : ChangeNerveGroupoid C 2)
      0 2 (by decide)) = f ≫ g := by
  change (ComposableArrows.mk₂ f g).map' 0 2 = f ≫ g
  exact ComposableArrows.Precomp.map_zero_succ_succ (ComposableArrows.mk₁ g) f 0 (by decide)

/-- Theorem 7.7 copying example. Read the composite inside the fixed category by selecting vertices
zero and two of the given chain. -/
def twoEdgeChain_fixedLongArrow : fixedSourceObj ⟶ fixedTargetObj :=
  changeNerveEdge twoEdgeChain 0 2 (by decide)

/-- The long fixed edge is exactly the composite of the two original fixed arrows. -/
theorem twoEdgeChain_fixedLongArrow_comp :
    twoEdgeChain_fixedLongArrow = firstEdge ≫ secondEdge :=
  mk₂_longEdge firstEdge secondEdge

end SHIGURE.SemanticChanges.NativeCopyingChosenFixedComparisonExamples
