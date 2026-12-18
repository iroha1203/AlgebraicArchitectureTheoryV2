import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionTransfer

/-! # Recovery of variables and equations in Construction 13.4

Each term of the two-term complex is a product over an increasing cover.
Taking the fixed set to be empty identifies these products with the
relative groups, preserving every projection and restriction.
-/

namespace SHIGURE.Exhaustion.Equations
universe u v w
open Ariadne.Piece
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  {U : ℕ → Set I} (m : Monotone U)

/-- In either degree of Construction 13.4, a compatible family determines
one global assignment because the increasing stages cover every index. -/
theorem product_recovers (cov : ∀ i, ∃ n, i ∈ U n) :
    Recovers (ULift.{w} (∀ i, A i)) (fun n => ULift.{w} (Values A (U n)))
      (fun n => Ariadne.Four.raised (res A (m (Nat.le_succ n))))
      (fun n => Ariadne.Four.raised (cut A (U n))) := by
  let g : ULift.{w} (∀ i, A i) ≃ ULift.{w} ↥(Global A ∅) := {
    toFun x := ⟨⟨x.down, by
      change cut A ∅ x.down = 0
      funext i
      exact False.elim i.property⟩⟩
    invFun x := ⟨x.down.val⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let e (n : ℕ) : ULift.{w} (Values A (U n)) ≃ ULift.{w} ↥(Relative A ∅ (U n)) := {
    toFun x := ⟨⟨x.down, (mem_relative A ∅ x.down).mpr fun _ h => False.elim h⟩⟩
    invFun x := ⟨x.down.val⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  refine transfer g e ?_ ?_ (raised.{u,v,w} A ∅ m cov)
  · intro n x
    rfl
  · intro n y
    rfl

end SHIGURE.Exhaustion.Equations
