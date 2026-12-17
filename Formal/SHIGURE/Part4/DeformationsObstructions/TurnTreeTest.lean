import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeRoot
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphTest

/-! # The two possible roots of the same directed edge -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph.Test
variable {m : ℕ} [NeZero m]

/-- Starting at the source gives exactly the prescribed permutation at the target. -/
theorem from_source (a : ZMod m) :
    single.repair Set.univ (fun _ => a) false true = turn a := by
  have h := single.forward Set.univ (fun _ => a) tree false (e := ()) trivial
  exact h.trans (by change turn a * single.repair _ _ false false = _; rw [repair_root,mul_one])

/-- Starting at the target instead gives the inverse operation at the source. -/
theorem from_target (a : ZMod m) :
    single.repair Set.univ (fun _ => a) true false = (turn a)⁻¹ := by
  have h := single.backward Set.univ (fun _ => a) tree true (e := ()) trivial
  exact h.trans (by change (turn a)⁻¹ * single.repair _ _ true true = _; rw [repair_root,mul_one])

/-- A nonzero label rules out the assignment of two identity operations. -/
theorem not_constant (a : ZMod m) (h : a ≠ 0) :
    single.repair Set.univ (fun _ => a) false true ≠ 1 := by
  intro e
  apply h
  rw [from_source] at e
  exact (atZero_turn a).symm.trans ((congrArg atZero e).trans atZero_one)

end Graph.Test

end SHIGURE.Rotation
