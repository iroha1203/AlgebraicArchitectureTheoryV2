import Formal.SHIGURE.Part4.Ariadne.AffineDiffVertex
import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample

/-! # Testing vertex labels on a loop in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CellExample
universe u v
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- On the one-vertex presentation, the same endpoint need not
give zero difference. The matrix detects precisely whether the
linear part of the named loop moves the vertex label. -/
theorem loop_test (L R : Edge (Quiver.SingleObj Bool) → (A ≃ᵃ[k] A))
    (e : Edge (Quiver.SingleObj Bool)) (a : A) :
    diff0 L R (fun _ => a) e = 0 ↔ (R e).linear a = a := by
  rw [← vertex_test]
  change a - (R e a - R e 0) = 0 ↔ _
  rw [evaluate (R e) a, add_sub_cancel_right, sub_eq_zero, eq_comm]

/-- In characteristic different from two, negation on the same
loop distinguishes the zero label from the unit label. -/
theorem neg_loop (k : Type u) [Field k] [NeZero (2 : k)]
    (e : Edge (Quiver.SingleObj Bool)) :
    let R : Edge (Quiver.SingleObj Bool) → (k ≃ᵃ[k] k) :=
      fun _ => (LinearEquiv.neg k).toAffineEquiv
    diff0 R R (fun _ => 0) e = 0 ∧ diff0 R R (fun _ => 1) e ≠ 0 := by
  intro R
  rw [loop_test, ne_eq, loop_test]
  change -(0 : k) = 0 ∧ ¬ -(1 : k) = 1
  refine ⟨neg_zero, fun h => NeZero.ne (2 : k) ?_⟩
  exact (one_add_one_eq_two (R := k)).symm.trans (neg_eq_iff_add_eq_zero.mp h)

end SHIGURE.Ariadne.AffineTower
