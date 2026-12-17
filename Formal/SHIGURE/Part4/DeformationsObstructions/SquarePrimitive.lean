import Formal.SHIGURE.Part4.DeformationsObstructions.SquareSum

/-! # Constructing a primitive for any tuple of signed sum zero -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

open CategoryTheory Opposite
variable (m : ℕ) [NeZero m]

/-- The unique choice of partial sums starting at zero. -/
def partials (r : Fin 4 → ZMod m) : Fin 4 → ZMod m
  | 0 => 0
  | 1 => r 0
  | 2 => r 0 + r 1
  | 3 => r 0 + r 1 + r 2

/-- Once the first three differences are integrated the closing equation
is exactly the signed sum test. -/
theorem primitive (r : Fin 4 → ZMod m) (h : total m r = 0) :
    edges m (delta (coeff m) 0 ((vertices m).symm (partials m r))) = r := by
  funext i
  rw [edge_delta,AddEquiv.apply_symm_apply]
  rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) i with
    rfl | rfl | rfl | rfl
  · exact sub_zero _
  · exact add_sub_cancel_left _ _
  · exact add_sub_cancel_left _ _
  · exact (sub_zero _).trans (sub_eq_zero.mp h)

/-- The four-term equation is both necessary and sufficient in the original complex. -/
theorem exact_tuple (r : Cochains (coeff m) 1) :
    (∃ b, delta (coeff m) 0 b = r) ↔ total m (edges m r) = 0 := by
  refine ⟨?_,fun h => ⟨_,(edges m).injective (primitive m _ h)⟩⟩
  rintro ⟨b,rfl⟩
  exact total_delta m b

end SHIGURE.Rotation.Square
