import Formal.SHIGURE.Part6.IntegerSmithNormalForm.AffineSystems
import Mathlib.Data.Finset.Basic

/-! # Deleting records from an affine presentation (Theorem 18.3)

## Implementation notes

In (18.1), `none` marks a fixed background row and `some i` marks one of the
rows of record `i`. Filtering the original row indices keeps their order and
gives a map back to the input for each row of the smaller system. Padding
deleted rows with zeros would leave the solver with the original row count.
Only record labels need decidable equality for this step.
-/

namespace SHIGURE.Observation

open Smith Matrix

universe u v
variable {R : Type u} [CommRing R] {ι : Type v} [DecidableEq ι] {m n k : ℕ}

/-- Original row indices for the background and records selected in Theorem 18.3. -/
def retainedRows (owner : Fin m → Option ι) (s : Finset ι) : List (Fin m) :=
  (List.finRange m).filter fun j => (owner j).elim true fun i => decide (i ∈ s)

/-- Membership in `retainedRows` depends only on the label of the given row. -/
theorem mem_retainedRows_iff (owner : Fin m → Option ι) (s : Finset ι) (j : Fin m) :
    j ∈ retainedRows owner s ↔ owner j = none ∨ ∃ i ∈ s, owner j = some i := by
  cases h : owner j <;> simp [retainedRows, h, Option.elim]

/-- Delete the same rows from `C` and `d` in (18.1), preserving the parametrization. -/
def restrictRows (S : Smith.System R m n k) (owner : Fin m → Option ι) (s : Finset ι) :
    Smith.System R (retainedRows owner s).length n k where
  origin := S.origin
  generators := S.generators
  constraints := S.constraints.submatrix (retainedRows owner s).get id
  target := S.target ∘ (retainedRows owner s).get

/-- Theorem 18.3, affine deletion step. The restricted system imposes precisely
the original parametrization, the fixed rows and all rows of each retained record. -/
theorem restrictRows_iff (S : Smith.System R m n k) (owner : Fin m → Option ι)
    (s : Finset ι) (x : Fin n → R) :
    (restrictRows S owner s).Admits x ↔
      (∃ t, x = S.point t) ∧
      (∀ j, owner j = none → (S.constraints *ᵥ x) j = S.target j) ∧
      ∀ i ∈ s, ∀ j, owner j = some i → (S.constraints *ᵥ x) j = S.target j := by
  refine and_congr_right' (funext_iff.trans ?_)
  refine (List.forall_mem_iff_get (l := retainedRows owner s)
    (p := fun j => (S.constraints *ᵥ x) j = S.target j)).symm.trans ?_
  constructor
  · intro h
    exact ⟨fun j hj => h j ((mem_retainedRows_iff _ _ _).mpr (.inl hj)),
      fun i hi j hj => h j ((mem_retainedRows_iff _ _ _).mpr (.inr ⟨i, hi, hj⟩))⟩
  · rintro ⟨hb, hs⟩ j hj
    rcases (mem_retainedRows_iff _ _ _).mp hj with h | ⟨i, hi, h⟩
    · exact hb j h
    · exact hs i hi j h

end SHIGURE.Observation
