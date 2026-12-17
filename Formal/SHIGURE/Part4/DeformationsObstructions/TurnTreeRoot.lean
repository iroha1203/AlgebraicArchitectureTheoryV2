import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeLaw

/-! # Uniqueness of tree repairs on the actual region in Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph
variable {m : ℕ} [NeZero m] (G : Graph V E) (A : Set (V ⊕ E)) (c : E → ZMod m)
variable [Finite E]

/-- An assignment satisfying the forward edge law and root condition
agrees on the region with the explicit construction. No condition on
the values outside the region is imposed or inferred. -/
theorem repair_unique (t : G.Tree A) (r : V) (hr : Sum.inl r ∈ A)
    (p : V → rotations m)
    (hp : ∀ e : E, Sum.inr e ∈ A → p (G.dst e) = turn (c e) * p (G.src e))
    (hz : p r = 1) (x : V) (hx : Sum.inl x ∈ A) : p x = G.repair A c r x := by
  apply atZero_injective
  rw [evaluate_repair]
  refine G.potential_unique A c t r hr (fun y => atZero (p y)) ?_ ?_ x hx
  · intro e he
    dsimp only
    rw [hp e he,atZero_mul,atZero_turn,add_sub_cancel_right]
  · dsimp only
    rw [hz,atZero_one]

end Graph

end SHIGURE.Rotation
