import Formal.SHIGURE.Part4.Ariadne.ChangeFrame
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # A new reference can obey the face law but move a forbidden edge

## Implementation notes

Shift the second loop to the repair in the full scope, then test
the physical constraints of the empty scope. This distinguishes
a change of reference from permission to change the operation.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The shifted reference has zero defect on the face. -/
theorem shifted_zero (g : G) : ((frame g).rebase (rightOnly g)).delta = 0 := by
  rw [Frame.rebase_delta, right_equation, add_neg_cancel]

/-- The second, forbidden loop. -/
def secondLoop : layout.Candidate := ⟨⟨vertex, vertex, true⟩, rfl⟩

/-- The new reference itself fails the original constraint for nonidentity comparison. -/
theorem shifted_moves (g : G) (hg : g ≠ 1) :
    ((selection G).rebase (rightOnly g)).base secondLoop.val ≠
      (selection G).base secondLoop.val := by
  rw [Selection.rebase_base, ne_eq, Selection.adjusted_eq_base]
  exact fun e => hg ((delta_iff g ()).mp ((delta_coordinate g ()).trans e))

/-- Applying the negative shift restores exactly the forbidden operation. -/
theorem shifted_restores (g : G) :
    ((selection G).rebase (rightOnly g)).adjusted (-(rightOnly g)) secondLoop.val =
      (selection G).base secondLoop.val :=
  ((selection G).rebase_fixed _ _ _).mpr rfl

end SHIGURE.Ariadne.ReferenceExample
