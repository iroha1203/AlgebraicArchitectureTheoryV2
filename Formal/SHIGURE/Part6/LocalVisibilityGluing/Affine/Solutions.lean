import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Data
import Mathlib.Data.Finset.Sort

/-! # Computing each local solution family

Proposition 20.26, the empty factor test and the local parametrizations.

## Implementation notes

We eliminate the parameters of each patch by Lemma 19.6 over a field
or by Lemma 21.24 over the integers. Failure at a single patch returns
that patch and a proof of emptiness. Otherwise the individual particular
solutions provide an origin of the product. They have no assumed
compatibility, public or actual.
-/

namespace SHIGURE.LocalVisibility.Affine.Data

open Matrix Smith
universe r i d
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d} (D : Data R I E)

/-- Coordinates of any local solution satisfy the input affine system. -/
theorem admits_solution (i : I) (a : D.F i) : (D.system i).Admits a.val.val :=
  (D.admits_iff i _).mpr ⟨a, rfl⟩

/-- One empty solution set prevents the existence of any family. -/
theorem empty_product {i : I} (h : IsEmpty (D.F i)) : IsEmpty (∀ i, D.F i) :=
  ⟨fun x => h.false (x i)⟩

/-- The empty-factor branch of Proposition 20.26 is faithful for every
choice of public comparison. -/
theorem faithful_of_empty {i : I} (h : IsEmpty (D.F i)) {q : E → ℕ}
    (Q : ∀ d, Mat R (q d) (D.w d)) : D.shared.Faithful D.F (D.u Q) :=
  (D.shared.faithful_iff _ _).mpr fun x => ((D.empty_product h).false x).elim

variable [IsDomain R] [DecidableEq R] (s : Strategy R)

/-- Local elimination fails exactly on an empty solution set. -/
theorem solve_none_iff (i : I) : (D.system i).solve s = none ↔ IsEmpty (D.F i) := by
  rw [System.solve_none_iff]
  exact ⟨fun h => ⟨fun x => h ⟨_, D.admits_solution i x⟩⟩,
    fun h ⟨x, hx⟩ => h.false (D.solution i x hx)⟩

/-- Solve all local systems, returning a family or a patch with a proof
of inconsistency. This also returns the empty tuple when there are no patches. -/
def solvePatches [Fintype I] [LinearOrder I] :
    (∀ i, D.F i) ⊕ {i // IsEmpty (D.F i)} :=
  match inspectAll (Finset.univ.sort (· ≤ ·)) (fun _ => by simp)
      (fun i => ((D.system i).solve s).isSome) with
  | .inl h => .inl fun i =>
      D.solution i _ ((D.system i).solve_some s (Option.some_get (h i)).symm)
  | .inr i => .inr ⟨i.val, (D.solve_none_iff s i.val).mp (by
      cases he : (D.system i.val).solve s with
      | none => rfl
      | some x => exact (i.property (by rw [he]; rfl)).elim)⟩

/-- The number of local parameters after solving the Law equations. -/
def k (i : I) : ℕ := D.m i - ((D.system i).form s).diag.rank

/-- Generators in the original patch coordinates, allowing linear dependence. -/
def dirs (i : I) : Mat R (D.n i) (D.k s i) := (D.system i).directions s

/-- The local product factor in Proposition 20.26, for the given origin. -/
def localPoint (i : I) (a : D.F i) (t : Fin (D.k s i) → R) : D.F i :=
  D.solution i (a.val.val + D.dirs s i *ᵥ t)
    (((D.system i).all_points s (D.admits_solution i a) _).mpr ⟨t, rfl⟩)

/-- The affine parameter construction recovers the stated coordinates. -/
theorem localPoint_val (i : I) (a : D.F i) (t : Fin (D.k s i) → R) :
    (D.localPoint s i a t).val.val = a.val.val + D.dirs s i *ᵥ t := rfl

/-- The columns describe all local solutions, even when the given lattice
presentation has redundant columns. -/
theorem localPoint_surjective (i : I) (a : D.F i) :
    Function.Surjective (D.localPoint s i a) := by
  intro x
  obtain ⟨t, ht⟩ := ((D.system i).all_points s (D.admits_solution i a) _).mp
    (D.admits_solution i x)
  exact ⟨t, Subtype.ext (Subtype.ext ht.symm)⟩

end SHIGURE.LocalVisibility.Affine.Data
