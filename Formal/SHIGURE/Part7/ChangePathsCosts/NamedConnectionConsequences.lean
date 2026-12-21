import Formal.SHIGURE.Part7.ChangePathsCosts.NamedConnectionMigration
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # The path graph and the initial connection set (Appendix E.2 and E.5)

## Implementation notes

Use the subtype of connection sets satisfying the primitive Law. Its inherited order is
inclusion, so mathlib's category of a preorder supplies the hom-sets and their composition.
This retains the edge names when comparing two initial objects. The path example uses
`SimpleGraph.pathGraph` on `Fin n`, including paths whose vertex count is arbitrarily large.
-/

namespace SHIGURE.NamedConnectionMigration

open CategoryTheory CategoryTheory.Limits Finset SimpleGraph

section Initial

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset V)

/-- Proposition E.7(1). The cut, viewed as an object of the inclusion category. -/
def cutObject : {A : Finset G.edgeSet // Law G (M, A)} :=
  ⟨cut G M, (isLeast_cut G M).1⟩

/-- Proposition E.7(1). Inclusion gives the unique arrow out of the cut to each object. -/
noncomputable def cutInitial : IsInitial (cutObject G M) :=
  IsInitial.ofUniqueHom (fun A => homOfLE (show cutObject G M ≤ A from
    (isLeast_cut G M).2 A.property)) (fun _ _ => Subsingleton.elim _ _)

/-- Initiality characterizes this particular set of edge names, up to equality. -/
theorem isInitial_iff_eq_cut (A : {A : Finset G.edgeSet // Law G (M, A)}) :
    Nonempty (IsInitial A) ↔ A.1 = cut G M := by
  constructor
  · rintro ⟨h⟩
    exact le_antisymm (show A ≤ cutObject G M from leOfHom (h.to _))
      ((isLeast_cut G M).2 A.property)
  · intro h
    have he : A = cutObject G M := Subtype.ext h
    rw [he]
    exact ⟨cutInitial G M⟩

end Initial

/-- First consequence of Theorem E.4 for the actual path graph of every positive size. -/
theorem path_law_empty_iff (n : ℕ) (M : Finset (Fin (n + 1))) :
    Law (pathGraph (n + 1)) (M, ∅) ↔ M = ∅ ∨ M = univ :=
  law_empty_iff _ (pathGraph_connected n) M

/-- On a path longer in vertex count than the width bound, every migration needs a name. -/
theorem path_no_connection_impossible {w n : ℕ} (h : w < n) :
    ¬ ∃ p, Run (pathGraph n) w (start _) p ∧ peak (pathGraph n) p = 0 := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n => exact no_connection_impossible _ (pathGraph_connected n) (by simpa using h)

/-- Theorem E.4 on the two-vertex path, with the two possible positive width bounds. -/
theorem two_vertex_minPeak :
    minPeak (⊤ : SimpleGraph Bool) 1 (by decide) = 1 ∧
      minPeak (⊤ : SimpleGraph Bool) 2 (by decide) = 0 := by
  decide

/-- One temporary name suffices to reduce the required width from two to one. -/
theorem two_vertex_requiredWidth :
    requiredWidth (⊤ : SimpleGraph Bool) 0 = 2 ∧
      requiredWidth (⊤ : SimpleGraph Bool) 1 = 1 := by
  decide

end SHIGURE.NamedConnectionMigration
