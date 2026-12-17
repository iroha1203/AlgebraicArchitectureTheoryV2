import Mathlib.Tactic.Abel
import Formal.SHIGURE.Part4.Ariadne.NetworkInputOperations

/-! # Composing the corrected primitive maps of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- Corrections listed in the order of the table.
Both parameter operations remain fixed. -/
def values (u h z v : F) (d : Edge (SingleObj Name)) : F :=
  match name d with
  | .e => u
  | .a => h
  | .b => z
  | .c => v
  | _ => 0

variable (reflect : Bool) (x y u h z v : F)

/-- These are the actual translations after the primitive operations. -/
def corrected (d : Edge (SingleObj Name)) : F ≃ᵃ[F] F :=
  shift F (values u h z v d) * ops reflect x y d

/-- Both inputs use the same first composite. -/
theorem first_word (t : F) :
    word (corrected reflect x y u h z v) (cells.left false) t = t + u + z := by
  change u + (z + t) = _
  ac_rfl

/-- The two occurrences of the reflection cancel the h terms
and reverse the contribution of the shared candidate. -/
theorem reflected_word (t : F) :
    word (corrected true x y u h z v) (cells.left true) t = t + u - z + v := by
  change u + (h + -(z + (h + -(v + t)))) = _
  abel

/-- Replacing the reflection by the identity retains both copies
of h and changes the sign of the shared contribution. -/
theorem straight_word (t : F) :
    word (corrected false x y u h z v) (cells.left true) t = t + u + 2 * h + z + v := by
  change u + (h + (z + (h + (v + t)))) = _
  rw [two_mul]
  ac_rfl

/-- The original inputs remain the actual right sides in both laws. -/
theorem inputs (t : F) :
    word (corrected reflect x y u h z v) (cells.right false) t = t + x ∧
    word (corrected reflect x y u h z v) (cells.right true) t = t + y := by
  change 0 + (x + t) = _ ∧ 0 + (y + t) = _
  rw [zero_add, zero_add, add_comm x, add_comm y]
  exact ⟨rfl, rfl⟩

end SHIGURE.Ariadne.Network
