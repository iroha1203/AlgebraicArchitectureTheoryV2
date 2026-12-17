import Formal.SHIGURE.Part4.Ariadne.RecodeData

/-! # Assembly trees by successive parent maps in Theorem 11.7

## Implementation notes

Each node at a given level has one parent. To run independent branches
in either order, carry an unchanged node to the next level by a unary
parent. Thus a tree with leaves J starts with the identity on J and ends
at the constant map to one point. A forest may stop earlier. Fibers of
the successive maps record the actual children, including empty fibers.
The order in which levels are composed is part of the data.
-/

namespace SHIGURE.Ariadne.Tree
universe l v
variable {J : Type l}

/-- Theorem 11.7, step 4. A finite sequence of parent maps with typed input and output
partitions. No assumption of distinct cells is imposed on the leaves. -/
inductive Forest : {I : Type v} → (J → I) → {P : Type v} → (J → P) → Type (max l (v+1))
  /-- The identity assembly on a given partition. -/
  | start {I : Type v} (σ : J → I) : Forest σ σ
  /-- One further layer with children determined by the fibers of r. -/
  | parent {I P Q : Type v} {σ : J → I} {τ : J → P} (t : Forest σ τ)
      (r : P → Q) : Forest σ (r ∘ τ)

end SHIGURE.Ariadne.Tree
