import Formal.SHIGURE.Part4.DeformationsObstructions.TurnMatchEntry

/-! # Strict gluing of actual cyclic permutations in Section 12.4

Choose a member at each vertex to recover its operation. For an edge,
use the member covering the edge to check the law at both endpoints.
Agreement at shared vertices makes these two choices compatible.
-/

noncomputable section
namespace SHIGURE.Rotation
universe u v i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech
variable [LinearOrder I] {U : I → Set (V ⊕ E)}
variable (G : Graph V E) (c : E → ZMod m)

/-- Uniqueness in Section 12.4 follows by reading each vertex in one restriction. -/
theorem collect_injective (covers : ∀ z, ∃ j, z ∈ U j) :
    Function.Injective (G.collect c U) := by
  intro x y h
  apply Subtype.ext
  funext v
  obtain ⟨j,hj⟩ := covers (Sum.inl v.val)
  exact congrArg (fun q : {p : G.Families c U // G.Agrees c p} =>
    entry q.val (point j) v.val (point_mem hj)) h

/-- Existence in Section 12.4 uses closedness to read the law inside a single member. -/
theorem collect_surjective (closed : ∀ j, G.Closed (U j)) (covers : ∀ z, ∃ j, z ∈ U j) :
    Function.Surjective (G.collect c U) := by
  rintro ⟨p,a⟩
  let x : V → rotations m := fun v =>
    entry p (point (covers (Sum.inl v)).choose) v (point_mem (covers (Sum.inl v)).choose_spec)
  have local_eq (s : Simplex I 0) (v : V) (hv : Sum.inl v ∈ (overlap U s).val) :
      x v = entry p s v hv :=
    common_entry a (point (covers (Sum.inl v)).choose) s v
      (point_mem (covers (Sum.inl v)).choose_spec) hv
  refine ⟨⟨fun v => x v.val,?_⟩,?_⟩
  · intro e _ _ _
    obtain ⟨j,hj⟩ := covers (Sum.inr e)
    obtain ⟨hs,ht⟩ := closed j e hj
    change x (G.dst e) = turn (c e) * x (G.src e)
    rw [local_eq (point j) _ (point_mem ht),local_eq (point j) _ (point_mem hs)]
    exact (p (point j)).property e (point_mem hj) (point_mem hs) (point_mem ht)
  · apply Subtype.ext
    funext s
    apply Subtype.ext
    funext v
    exact local_eq s v.val v.property

/-- Strict matching for the semantic states of Theorem 12.6 on any closed graph cover. -/
theorem collect_bijective (closed : ∀ j, G.Closed (U j)) (covers : ∀ z, ∃ j, z ∈ U j) :
    Function.Bijective (G.collect c U) :=
  ⟨G.collect_injective c covers,G.collect_surjective c closed covers⟩

end Graph
end SHIGURE.Rotation
