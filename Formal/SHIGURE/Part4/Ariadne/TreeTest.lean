import Formal.SHIGURE.Part4.Ariadne.TreeRun
import Formal.SHIGURE.Part4.Ariadne.TreeExample
import Formal.SHIGURE.Part4.Ariadne.LevelExample

/-! # Different first pair, same final operations and all the same arrows -/

noncomputable section
namespace SHIGURE.Ariadne.Tree
open ReferenceExample CellExample
universe u
variable (k : Type u) [Field k]

/-- For the step 4 example, read whether two leaves have already met before the last operation. -/
private def together {I P : Type} {σ : Fin 3 → I} {τ : Fin 3 → P}
    (t : Forest σ τ) (a b : Fin 3) : Prop := by
  induction t with
  | start => exact False
  | @parent _ _ _ s _ _ _ => exact s a = s b

/-- Negative test for Theorem 11.7, step 4. The fixed leaves 0 and 1
meet at different stages, so the orders are genuinely distinct. -/
theorem different_orders : leftTree ≠ rightTree := by
  intro eq
  have h : together leftTree 0 1 := rfl
  rw [eq] at h
  exact Bool.noConfusion (show (true : Bool) = false from h)

/-- Theorem 11.7, step 4. For the actual repeated three-leaf cover these different orders
induce exactly the same functor on each permitted groupoid. -/
theorem triple_order (S : Set hiddenLayout.Candidate) :
    letI := scalar_finite k
    let H := frame (1 : Multiplicative k)
    let e : hiddenLayout.P.Fixed H := fun _ h => False.elim h
    (route k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover
      triple_covers.2 S leftTree).run =
    (route k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover
      triple_covers.2 S rightTree).run := by
  letI := scalar_finite k
  exact order k (scalar_linear k) hiddenLayout (frame (1 : Multiplicative k))
    (fun _ h => False.elim h) cells_isFinite tripleCover triple_covers.2 S leftTree rightTree

end SHIGURE.Ariadne.Tree
