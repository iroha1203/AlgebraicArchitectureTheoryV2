import Formal.SHIGURE.Part4.Ariadne.ConnectData
import Formal.SHIGURE.Part4.Ariadne.GapTest
import Formal.SHIGURE.Part4.Ariadne.PastingExample

/-! # Actual input classes for the connecting morphism of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- Two identical pieces covering every cell of the loop presentation. -/
theorem doubleWhole : Closed.Covers (Mayer.pieces (Closed.whole cells) (Closed.whole cells)) :=
  ⟨fun _ => ⟨true, trivial⟩, fun _ => ⟨true, trivial⟩,
    fun _ => ⟨true, trivial⟩, fun _ => ⟨true, trivial⟩⟩

/-- Equal shifts give zero in the target by additivity. -/
theorem constantLoops_connect_zero (g : G) :
    Connect.connecting freeLayout.P _ _ (frame (1 : G)) doubleWhole
      (Gap.overlapClass (constantLoops g) (constantLoops g)) = 0 := by
  rw [constantLoops_zero]
  exact map_zero _

/-- A nonzero input forces the two negative corrections to differ. -/
theorem negative_ne (g h : G) (hne : g ≠ h) :
    -(constantLoops g).solve.h ≠ -(constantLoops h).solve.h := by
  intro e
  have he : constantLoops g = constantLoops h :=
    (localRepairEquiv _ _ _).injective (LocalSolution.ext (neg_injective e))
  exact hne ((constantLoops_reident_iff g h).mp (by rw [he]; exact ⟨𝟙 _⟩))

end SHIGURE.Ariadne.ReferenceExample
