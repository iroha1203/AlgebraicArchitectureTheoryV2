import Formal.SHIGURE.Part4.Ariadne.AdjustmentDefect
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample

/-! # Correcting only the right edge in Lemma 11.3

## Implementation notes

The two named loops have identical reference operations. The face
comparison can be any element of an abelian group. Correcting the
right edge by that element compensates for the comparison, whereas
leaving both edges unchanged fails for a nonidentity element.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- Restrict the correction to the second named edge. -/
def rightOnly (g : G) : (selection G).C1 :=
  fun e => if (e.2.2 : Bool) then coordinate e.2.1 g else 0

/-- The correction of the right edge enters with a minus sign. -/
theorem right_equation (g : G) :
    (selection G).d1 cells (rightOnly g) = -(frame g).delta := by
  funext f
  rw [Selection.d1_face, Pi.neg_apply, delta_coordinate]
  change (selection G).T _ (loop false) - (selection G).T _ (loop true) = _
  rw [loop, loop, Selection.T_edge, Selection.T_edge]
  exact zero_sub _

/-- The actual comparison succeeds after the correction. -/
theorem repaired (g : G) (f : cells.F) :
    Operations.path ((selection G).adjusted (rightOnly g)) (cells.left f) ≫
      arrow ((frame g).compare f) =
    Operations.path ((selection G).adjusted (rightOnly g)) (cells.right f) :=
  ((frame g).adjusted_iff _).mpr (right_equation g) f

/-- A zero correction cannot remove a nonidentity comparison. -/
theorem unchanged (g : G) (h : g ≠ 1) (f : cells.F) :
    Operations.path ((selection G).adjusted 0) (cells.left f) ≫
      arrow ((frame g).compare f) ≠
    Operations.path ((selection G).adjusted 0) (cells.right f) := by
  intro e
  have eq := ((frame g).adjusted_defect_iff 0 f 0).mp (by
    rw [Selection.act_zero, Category.comp_id]
    exact e)
  rw [map_zero, add_zero] at eq
  exact h ((delta_iff g f).mp eq.symm)

end SHIGURE.Ariadne.ReferenceExample
