import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordKernel

/-! # Actual semantic relations on a single directed edge -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

namespace Test
open FreeAbelianGroup

/-- Identity on both endpoints is killed. -/
theorem one_relation :
    of (repeatOp (m := m) (Set.univ : Set (Bool ⊕ Unit)) 1) ∈
      relations m (Set.univ : Set (Bool ⊕ Unit)) :=
  (of_relation _).mpr (map_one _)

/-- A nonzero turn on both endpoints survives the generated relation subgroup. -/
theorem nonzero_relation [NeZero m] (a : ZMod m) (h : a ≠ 0) :
    of (repeatOp (Set.univ : Set (Bool ⊕ Unit)) (turn a)) ∉
      relations m (Set.univ : Set (Bool ⊕ Unit)) := by
  intro e
  have b := congrArg (fun s : atoms m (Set.univ : Set (Bool ⊕ Unit)) =>
    atZero (s.val ⟨false,trivial⟩)) ((of_relation _).mp e)
  exact h ((atZero_turn a).symm.trans b)

end Test

end Graph
end SHIGURE.Rotation
