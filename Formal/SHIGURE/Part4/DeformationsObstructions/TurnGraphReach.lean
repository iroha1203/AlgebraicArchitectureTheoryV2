import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphData

/-! # Propagating equalities along undirected paths -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph
variable {G : Graph V E} {A : Set (V ⊕ E)}

/-- A present edge connects its two endpoints. -/
theorem across {e : E} (he : Sum.inr e ∈ A) : G.Reach A (G.src e) (G.dst e) :=
  .rel _ _ ⟨e,he,rfl,rfl⟩

/-- Equality on each edge propagates in either direction and along each chain. -/
theorem propagate {Y : Type w} (f : V → Y)
    (h : ∀ e : E, Sum.inr e ∈ A → f (G.src e) = f (G.dst e))
    {x y : V} (p : G.Reach A x y) : f x = f y := by
  induction p with
  | rel x y a =>
    obtain ⟨e,he,rfl,rfl⟩ := a
    exact h e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-- Nonempty closed subgraphs have actual vertices even if an edge is given first. -/
theorem vertex (c : G.Closed A) (h : A.Nonempty) : ∃ x : V, Sum.inl x ∈ A := by
  obtain ⟨x|e,hx⟩ := h
  · exact ⟨x,hx⟩
  · exact ⟨_,(c e hx).1⟩

/-- A loop violates the deletion condition independently of any edge labels. -/
theorem not_loop (t : G.Tree A) {e : E} (he : Sum.inr e ∈ A) : G.src e ≠ G.dst e := by
  intro h
  apply t.2.2 e he
  rw [h]
  exact .refl _

end Graph

end SHIGURE.Rotation
