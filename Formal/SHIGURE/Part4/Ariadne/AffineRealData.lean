import Formal.SHIGURE.Part4.Ariadne.AffineBasisFace
import Formal.SHIGURE.Part4.Ariadne.AffineDiffEdge
import Formal.SHIGURE.Part4.Ariadne.AffineDiffVertex
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Equations on primitive affine tables in Theorem 11.13

## Implementation notes

A row of corrections has one vector per named edge. The vertex test is
on all edges, including forbidden ones. Thus a vector stabilizing all
operations is retained as a morphism. Neither type needs a chosen
solution, bases, an enumeration of paths, or a decision procedure.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

/-- The signed face equation of Theorem 11.5 with the two
support restrictions of Definition 11.4, read from tables. -/
abbrev Rows :=
  {a : Edge V → A // (∀ d ∈ D.P.edges, a d = 0) ∧
    (∀ d : D.Candidate, d ∉ S → a d.val = 0) ∧
    edgeTest T K a = -faceDefect T K c}

/-- The vertex labels identifying a pair of rows. The change at
a forbidden edge is necessarily zero for two valid rows. -/
abbrev Moves (a b : Edge V → A) :=
  {v : V → A // (∀ x ∈ D.P.vertices, v x = 0) ∧ b = a + vertexTest T v}

end SHIGURE.Ariadne.AffineTower
