import Formal.SHIGURE.Part7.ChangePathsCosts.TreeOptimization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-! # Computing the orientation of a finite tree for Theorem E.6

## Implementation notes

The input is the undirected tree of bags with one chosen root. A simple path is shorter
than the number of vertices, so mathlib enumerates these paths finitely. In a tree there
is exactly one path to the root. Reading its second vertex computes the parent, and
reading its length computes the depth. This also identifies exactly which graph edges
the separator tests in the dynamic program check.
-/

namespace SHIGURE.TreeOptimization

open Finset SimpleGraph

universe u
variable {T : Type u} [Fintype T] [DecidableEq T] {G : SimpleGraph T}
  [DecidableRel G.Adj] (hG : G.IsTree) (r : T)

/-- Select the unique path computationally from the finite path enumeration. -/
def towardRoot (t : T) : G.Path t r :=
  (univ : Finset (G.Path t r)).choose (fun _ => True) (by
    obtain ⟨p, hp, hu⟩ := hG.existsUnique_path t r
    exact ⟨⟨p, hp⟩, ⟨mem_univ _, trivial⟩, fun q _ => Subtype.ext (hu q.val q.property)⟩)

/-- Uniqueness lets the computed path be identified with any exhibited simple path. -/
theorem towardRoot_eq {t : T} {p : G.Walk t r} (hp : p.IsPath) :
    (towardRoot hG r t).val = p :=
  congrArg Subtype.val (hG.IsAcyclic.path_unique (towardRoot hG r t) ⟨p, hp⟩)

/-- Parent pointers and levels for the leaf-to-root sweep. -/
def orient : Layout T where
  root := r
  parent t := (towardRoot hG r t).val.snd
  depth t := (towardRoot hG r t).val.length

/-- The root path has length zero. -/
theorem orient_root_depth : (orient hG r).depth r = 0 := by
  change (towardRoot hG r r).val.length = 0
  rw [towardRoot_eq hG r Walk.IsPath.nil]
  rfl

/-- The parent edge is an actual tree edge and consumes exactly one level. -/
theorem orient_parent {t : T} (ht : t ≠ r) :
    G.Adj t ((orient hG r).parent t) ∧
    (orient hG r).depth ((orient hG r).parent t) + 1 = (orient hG r).depth t := by
  have aux {a b : T} (p : G.Walk a b) (hp : p.IsPath) (hne : a ≠ b) :
      G.Adj a p.snd ∧ (towardRoot hG b p.snd).val.length + 1 = p.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons h q =>
      rw [Walk.snd_cons, towardRoot_eq hG _ hp.of_cons, Walk.length_cons]
      exact ⟨h, rfl⟩
  exact aux _ (towardRoot hG r t).property ht

/-- Every finite input tree supplies the strict level property of the dynamic program. -/
theorem orient_ordered : (orient hG r).Ordered := by
  intro t ht
  exact Nat.lt_of_succ_le (orient_parent hG r ht).2.le

/-- A new edge entering the path to the root from outside its support is a parent edge. -/
theorem orient_parent_of_notMem {t u : T} (h : G.Adj t u)
    (hn : t ∉ (towardRoot hG r u).val.support) :
    t ≠ r ∧ (orient hG r).parent t = u := by
  constructor
  · rintro rfl
    exact hn (towardRoot hG _ u).val.end_mem_support
  · change (towardRoot hG r t).val.snd = u
    rw [towardRoot_eq hG r ((towardRoot hG r u).property.cons (h := h) hn), Walk.snd_cons]

/-- No test along an original undirected edge is lost when the tree is oriented. -/
theorem adj_iff_orient_parent {t u : T} :
    G.Adj t u ↔
      (t ≠ r ∧ (orient hG r).parent t = u) ∨ (u ≠ r ∧ (orient hG r).parent u = t) := by
  constructor
  · intro h
    by_cases ht : t ∈ (towardRoot hG r u).val.support
    · have hu := hG.IsAcyclic.ne_mem_support_of_support_of_adj_of_isPath
        (towardRoot hG r u).property.reverse (towardRoot hG r t).property.reverse
        h.symm (by simpa using ht)
      exact Or.inr (orient_parent_of_notMem hG r h.symm (by simpa using hu))
    · exact Or.inl (orient_parent_of_notMem hG r h ht)
  · rintro (⟨ht, rfl⟩ | ⟨hu, rfl⟩)
    · exact (orient_parent hG r ht).1
    · exact (orient_parent hG r hu).1.symm

end SHIGURE.TreeOptimization
