import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeUnique
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnStepRead

/-! # Transport of actual cyclic permutations on every edge of a tree -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph
variable {m : ℕ} [NeZero m] (G : Graph V E) (A : Set (V ⊕ E)) (c : E → ZMod m)
variable [Finite E]

/-- Construct the actual permutation at a vertex with root r. -/
def repair (r x : V) : rotations m :=
  turn (G.potential A c r x)

/-- Evaluation of the constructed state gives the independently computed potential. -/
theorem evaluate_repair (r x : V) : atZero (G.repair A c r x) = G.potential A c r x :=
  atZero_turn _

/-- The initial operation is the identity. -/
theorem repair_root (r : V) : G.repair A c r r = 1 :=
  atZero_injective (by rw [evaluate_repair,potential_root,atZero_one])

/-- Traversing a directed edge forward composes its actual prescribed operation. -/
theorem forward (t : G.Tree A) (r : V) {e : E} (he : Sum.inr e ∈ A) :
    G.repair A c r (G.dst e) = turn (c e) * G.repair A c r (G.src e) := by
  unfold repair
  rw [← turn_add,← sub_eq_iff_eq_add.mp (G.potential_sub A c t r he)]

/-- Traversing the edge backwards composes the inverse permutation. -/
theorem backward (t : G.Tree A) (r : V) {e : E} (he : Sum.inr e ∈ A) :
    G.repair A c r (G.src e) = (turn (c e))⁻¹ * G.repair A c r (G.dst e) := by
  rw [G.forward A c t r he,inv_mul_cancel_left]

/-- Evaluation at zero yields the desired independent equation lift. -/
theorem equation (t : G.Tree A) (r : V) {e : E} (he : Sum.inr e ∈ A) :
    atZero (G.repair A c r (G.dst e)) - atZero (G.repair A c r (G.src e)) = c e := by
  rw [evaluate_repair,evaluate_repair]
  exact G.potential_sub A c t r he

end Graph

end SHIGURE.Rotation
