import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeSum

/-! # Uniqueness of the rooted displacement on the actual vertices -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph
variable (G : Graph V E) (A : Set (V ⊕ E)) {M : Type w} [AddCommGroup M] (c : E → M)
open scoped Classical

/-- Two solutions have equal differences at adjacent vertices. -/
theorem difference {p q : V → M}
    (hp : ∀ e : E, Sum.inr e ∈ A → p (G.dst e) - p (G.src e) = c e)
    (hq : ∀ e : E, Sum.inr e ∈ A → q (G.dst e) - q (G.src e) = c e)
    {x y : V} (h : G.Reach A x y) : p x - q x = p y - q y := by
  apply propagate (fun v => p v - q v) _ h
  intro e he
  change p (G.src e) - q (G.src e) = p (G.dst e) - q (G.dst e)
  rw [sub_eq_iff_eq_add.mp (hp e he),sub_eq_iff_eq_add.mp (hq e he),add_sub_add_left_eq_sub]

/-- The potential is forced by the edge laws and the choice of root. -/
theorem potential_unique [Finite E] (t : G.Tree A) (r : V) (hr : Sum.inl r ∈ A)
    (p : V → M) (hp : ∀ e : E, Sum.inr e ∈ A → p (G.dst e) - p (G.src e) = c e)
    (hz : p r = 0) (x : V) (hx : Sum.inl x ∈ A) : p x = G.potential A c r x := by
  apply sub_eq_zero.mp
  exact (G.difference A c hp (fun _ => G.potential_sub A c t r)
    (t.2.1 x r hx hr)).trans (by rw [potential_root,hz,sub_self])

end Graph

end SHIGURE.Rotation
