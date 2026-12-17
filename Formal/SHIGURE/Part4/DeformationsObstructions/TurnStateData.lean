import Formal.SHIGURE.Part4.DeformationsObstructions.TurnTreeLaw

/-! # The two independent state spaces of the cyclic family in Section 12.4

## Implementation notes

A region carries values only at its actual vertices. Quantifying over
the two endpoint membership proofs keeps restriction literal and avoids
transporting the proof that each member of the diagram is closed.
Closedness supplies these proofs at every retained edge.
 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ} [NeZero m]
namespace Graph

variable (G : Graph V E) (c : E → ZMod m) (A : Set (V ⊕ E))

/-- Actual vertex indices in a region. -/
abbrev Point (A : Set (V ⊕ E)) := {x : V // Sum.inl x ∈ A}

/-- A vertex operation belongs to the subgroup of actual cyclic permutations.
The forward law requires composition on the left by the given edge operation. -/
abbrev State := {p : Point A → rotations m //
  ∀ e : E, Sum.inr e ∈ A → ∀ (hs : Sum.inl (G.src e) ∈ A) (ht : Sum.inl (G.dst e) ∈ A),
    p ⟨G.dst e,ht⟩ = turn (c e) * p ⟨G.src e,hs⟩}

/-- Equation lifts are residue values satisfying the original edge differences. -/
abbrev Lift := {x : Point A → ZMod m //
  ∀ e : E, Sum.inr e ∈ A → ∀ (hs : Sum.inl (G.src e) ∈ A) (ht : Sum.inl (G.dst e) ∈ A),
    x ⟨G.dst e,ht⟩ - x ⟨G.src e,hs⟩ = c e}

/-- Evaluate every operation at zero. -/
def evaluateState (p : G.State c A) : G.Lift c A := by
  refine ⟨fun v => atZero (p.val v),fun e he hs ht => ?_⟩
  dsimp only
  rw [p.property e he hs ht,atZero_mul,atZero_turn,add_sub_cancel_right]

/-- Turn each residue into an actual iterate of the primitive permutation. -/
def recover (x : G.Lift c A) : G.State c A := by
  refine ⟨fun v => turn (x.val v),fun e he hs ht => ?_⟩
  rw [← turn_add,← sub_eq_iff_eq_add.mp (x.property e he hs ht)]

/-- Actual evaluation and recovery are inverse on solutions. -/
def states : G.State c A ≃ G.Lift c A where
  toFun := G.evaluateState c A
  invFun := G.recover c A
  left_inv p := Subtype.ext (funext fun v => atZero_injective (atZero_turn (atZero (p.val v))))
  right_inv x := Subtype.ext (funext fun v => atZero_turn (x.val v))

end Graph
end SHIGURE.Rotation
