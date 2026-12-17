import Formal.SHIGURE.Part4.Ariadne.ParameterLawFixed
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # An affine equation with no admissible value in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily.Loops
open Quiver CellExample
universe u
variable (k : Type u) [Field k]

/-- Both reference operations are the identity at every parameter. -/
def unit : Edge (SingleObj Bool) → (k ≃ₗ[k] k) := fun _ => 1

/-- A face with identical reference operations isolates its comparison.
There is a nonzero solution locus for a shifted comparison and no
solution at all for a nonzero constant. -/
theorem test (g : k →ᵃ[k] k) (v : k) :
    (Closed.whole cells).Fixed (actual (fun _ => 1) (unit k) (fun _ => 0) v cells
      (fun _ => g) (fun _ => rfl)) ↔ g v = 0 := by
  rw [fixed_iff]
  have h (f : cells.F) : defect (unit k) (fun _ => 0) cells (fun _ => g) f v = g v := by
    change g v + ((0 : k) + 0) - ((0 : k) + 0) = g v
    exact add_sub_cancel_right _ _
  simp only [h]
  exact ⟨fun a => a () trivial, fun a _ _ => a⟩

end SHIGURE.Ariadne.AffineFamily.Loops
