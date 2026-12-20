import Formal.SHIGURE.Part6.RepairObservation.Effective.Observation
import Mathlib.Data.ZMod.Basic

/-! # Integer and residue questions as additive observations

Setting 21.22 and Theorem 21.25.

## Implementation notes

The coefficient of each auxiliary variable specifies its cyclic answer
group. Taking its absolute value in the index of ZMod preserves each
divisibility condition, including at zero. This keeps integer and
residue rows in one matrix without making the answer to an exact
question finite.
-/

namespace SHIGURE.Correction.Effective.Rows

open Matrix
universe j
variable {J : Type j} {n : ℕ} (O : Rows ℤ J n)

/-- Response group for a single question, with exact integers at modulus zero. -/
abbrev Answer (j : J) := ZMod (O.m j).natAbs

/-- The question of Setting 21.22 as an additive map. -/
def ask (j : J) : (Fin n → ℤ) →+ O.Answer j :=
  AddMonoidHom.mk' (fun v => ((O.A *ᵥ v) j : O.Answer j)) (by
    intro v w
    simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add])

/-- A question evaluates exactly its original row before the reduction. -/
theorem ask_apply (j : J) (v : Fin n → ℤ) :
    O.ask j v = ((O.A *ᵥ v) j : ZMod (O.m j).natAbs) := rfl

/-- The selected observations in (21.15) with their actual output groups. -/
def observe (S : Finset J) : (Fin n → ℤ) →+ (∀ j : S, O.Answer j.val) :=
  AddMonoidHom.mk' (fun v j => O.ask j.val v) (fun v w => funext fun j =>
    map_add (O.ask j.val) v w)

/-- The original single answer is a projection of the selected observation. -/
theorem observe_apply (S : Finset J) (v : Fin n → ℤ) (j : S) :
    O.observe S v j = O.ask j.val v := rfl

/-- Equality in the actual target is agreement on the chosen labels. -/
theorem observe_eq_iff (S : Finset J) (v w : Fin n → ℤ) :
    O.observe S v = O.observe S w ↔ ∀ j ∈ S, O.ask j v = O.ask j w := by
  simp only [funext_iff, Subtype.forall, observe_apply]

/-- All questions of the full selection agree exactly when their
pointwise replies agree, also for an empty label type. -/
theorem observe_univ_iff [Fintype J] (v w : Fin n → ℤ) :
    O.observe Finset.univ v = O.observe Finset.univ w ↔ ∀ j, O.ask j v = O.ask j w := by
  simp only [observe_eq_iff, Finset.mem_univ, forall_const]

end SHIGURE.Correction.Effective.Rows
