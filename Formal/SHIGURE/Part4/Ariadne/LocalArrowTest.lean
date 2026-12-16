import Formal.SHIGURE.Part4.Ariadne.LocalArrowEquivalence
import Formal.SHIGURE.Part4.Ariadne.LocalArrowExample

/-! # A nonzero translation with zero differential in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- The local comparison has zero edge differential. -/
theorem localShift_closed (g : G) :
    LocalKernel.d0 freeLayout.P boundary (selection G) (localShift G g).vertex = 0 :=
  (add_eq_left.mp (localShift G g).translate.target.symm)

/-- The coordinate of the vertex still reads the full physical action. -/
theorem localShift_read (g : G) :
    (selection G).act ((localShift G g).vertex.val ⟨vertex, trivial⟩) = g := rfl

/-- Its image under the local equivalence is not the identity for a nonidentity shift. -/
theorem localShift_visible (g : G) (hg : g ≠ 1) :
    (LocalRepair.solveFunctor (frame (1 : G)) freeLayout.P boundary).map
      (localShift G g) ≠ 𝟙 _ := by
  intro e
  rw [← (LocalRepair.solveFunctor (frame (1 : G)) freeLayout.P boundary).map_id] at e
  have h : localShift G g = 𝟙 (localStatic G) :=
    (localReidentEquiv (localStatic G) (localStatic G)).injective e
  exact hg (congrArg (fun f : LocalReident (localStatic G) (localStatic G) =>
    arrow (f.app ⟨vertex, trivial⟩)) h)

end SHIGURE.Ariadne.ReferenceExample
