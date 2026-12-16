import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsReflect

/-! # Testing the declaration equations directly on the original sheaf maps

## Implementation notes

The identity functor suffices for the two reflection lemmas.
Only the markings change. No choice of representative remains in
the resulting test on the original relative sheaves.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge
universe u v w t a b c d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U) (A : (presentation S P).Raw K)

/-- The whole model presentation tests exactly the original unit and composition equations. -/
theorem valid_iff_edges :
    (presentation S P).valid K A ↔
      (∀ i s hi, edge K A i i s hi hi = 𝟙 _) ∧
      ∀ i j k s hi hj hk, edge K A j k s hj hk ≫ edge K A i j s hi hj =
        edge K A i k s hi hk := by
  rw [WholeContext.Presentation.valid_iff]
  apply and_congr
  · refine forall_congr' fun i => forall_congr' fun s => forall_congr' fun hi => ?_
    exact (Transition.Tests.unit_iff (𝟭 (ZariskiSheaf S)) (marking (A.obj i) ⟨s,hi⟩)
      (edge K A i i s hi hi) _ (component_comm K A i i s hi hi).symm).symm
  · refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
      forall_congr' fun s => forall_congr' fun hi => forall_congr' fun hj => forall_congr' fun hk => ?_
    exact (Transition.Tests.triple_iff (𝟭 (ZariskiSheaf S))
      (marking (A.obj k) ⟨s,hk⟩) (marking (A.obj j) ⟨s,hj⟩) (marking (A.obj i) ⟨s,hi⟩)
      (edge K A j k s hj hk) (edge K A i j s hi hj) (edge K A i k s hi hk) _ _ _
      (component_comm K A j k s hj hk).symm (component_comm K A i j s hi hj).symm
      (component_comm K A i k s hi hk).symm).symm

end SHIGURE.SheafSupport
