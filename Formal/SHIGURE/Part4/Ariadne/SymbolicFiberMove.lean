import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberPoint

/-! # Reidentifications before and after evaluation in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p : P)

/-- The linear map to the internal kernel is fixed in advance. -/
theorem gamma_eq : gamma (generate S M) s = gamma (atValue S M p) s := rfl

/-- The parameter coordinate is invariant under every vertex correction. -/
theorem parameter_move (a : Point (generate S M)) (b : B) :
    (move (generate S M) s a b).1.val.2 = a.1.val.2 :=
  add_zero _

/-- Inserting the parameter intertwines the two actions, with exactly
the same vertex labels and private kernel increments. -/
theorem insert_move (a : Point (atValue S M p)) (b : B) :
    insert S M p (move (atValue S M p) s a b) =
      move (generate S M) s (insert S M p a) b :=
  Prod.ext (Subtype.ext (Prod.ext rfl (add_zero p).symm)) rfl

/-- Even stabilizing labels are retained when comparing endpoints. -/
theorem move_iff (a d : Point (atValue S M p)) (b : B) :
    insert S M p d = move (generate S M) s (insert S M p a) b ↔
      d = move (atValue S M p) s a b := by
  rw [← insert_move, (insert_injective S M p).eq_iff]

end SHIGURE.Ariadne.Symbolic
