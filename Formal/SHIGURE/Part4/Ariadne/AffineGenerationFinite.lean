import Formal.SHIGURE.Part4.Ariadne.AffineRealData
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

/-! # Finite table enumeration for Theorem 11.13

## Implementation notes

Filter the full function spaces on named edges and vertices using
the tables of (11.3) and (11.11). Enumerating vertex labels themselves
keeps distinct stabilizers with the same effect on every edge.
The input needs decidable membership in the layout and permissions.
Each equation is decided by comparing entries in the finite vector space.
-/

namespace SHIGURE.Ariadne.AffineTower
universe v w t r s
variable {A : Type v} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {V : Type w} [Quiver.{t} V] [Fintype (Edge V)]
  (T : Edge V → A → A) (K : Cells.{w,t,r,s} V)

/-- Theorem 11.13. Test each correction on the fixed edges, the
unselected candidates and every named face of the finite presentation. -/
def rowList (c : K.F → A) (D : Layout K) (S : Set D.Candidate)
    [DecidableEq (Edge V)] [Fintype K.F] [DecidablePred (· ∈ D.P.edges)]
    [DecidablePred (· ∈ D.candidates)] [DecidablePred (· ∈ S)] :
    Fintype (Rows T K c D S) := by
  letI : Fintype D.Candidate := setFintype D.candidates
  refine Fintype.subtype (Finset.univ.filter (fun a : Edge V → A =>
    (∀ d ∈ D.P.edges, a d = 0) ∧
    (∀ d : D.Candidate, d ∉ S → a d.val = 0) ∧
    ∀ f : K.F, edgeTest T K a f = -faceDefect T K c f)) ?_
  intro a
  simp only [Finset.mem_filter_univ, funext_iff, Pi.neg_apply]

/-- Theorem 11.13. Recover every translation between two rows by testing
the fixed vertices and the change on each edge, including forbidden edges. -/
def moveList (D : Layout K) (a b : Edge V → A)
    [Fintype V] [DecidableEq V] [DecidablePred (· ∈ D.P.vertices)] :
    Fintype (Moves T K D a b) := by
  refine Fintype.subtype (Finset.univ.filter (fun v : V → A =>
    (∀ x ∈ D.P.vertices, v x = 0) ∧
    ∀ d : Edge V, b d = a d + vertexTest T v d)) ?_
  intro v
  simp only [Finset.mem_filter_univ, funext_iff, Pi.add_apply]

end SHIGURE.Ariadne.AffineTower
