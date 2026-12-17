import Formal.SHIGURE.Part4.DeformationsObstructions.TurnGraphReach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # An edge contribution to transport on a tree in Section 12.4

## Implementation notes

After deleting an edge, put its label on the component of its target
and zero elsewhere. Its difference along all other edges vanishes.
Subtracting its value at the root therefore counts the signed crossing
of this edge on the unique path, without choosing a path enumeration.
 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}

namespace Graph
variable (G : Graph V E) (A : Set (V ⊕ E)) {M : Type w} [AddCommGroup M] (c : E → M)
open scoped Classical

/-- Displacement on the target side of one edge, zero for an absent edge. -/
def contribution (e : E) (x : V) : M :=
  if Sum.inr e ∈ A ∧ G.Reach (A \ {Sum.inr e}) (G.dst e) x then c e else 0

/-- A present edge in a tree sees its own label exactly once. -/
theorem across_self (t : G.Tree A) {e : E} (he : Sum.inr e ∈ A) :
    G.contribution A c e (G.dst e) - G.contribution A c e (G.src e) = c e := by
  have h : ¬ G.Reach (A \ {Sum.inr e}) (G.dst e) (G.src e) :=
    fun p => t.2.2 e he (.symm _ _ p)
  unfold contribution
  rw [if_pos ⟨he,.refl _⟩,if_neg (fun k => h k.2),sub_zero]

/-- Every other present edge stays on the same side after deletion. -/
theorem across_other {e d : E} (he : Sum.inr e ∈ A) (h : d ≠ e) :
    G.contribution A c d (G.dst e) = G.contribution A c d (G.src e) := by
  have p := across (G := G) (e := e) (A := A \ {Sum.inr d})
    ⟨he,fun k => h (Sum.inr.inj k).symm⟩
  have eq : G.Reach (A \ {Sum.inr d}) (G.dst d) (G.dst e) ↔
      G.Reach (A \ {Sum.inr d}) (G.dst d) (G.src e) :=
    ⟨fun q => .trans _ _ _ q (.symm _ _ p),fun q => .trans _ _ _ q p⟩
  simp only [contribution,eq]

end Graph

end SHIGURE.Rotation
