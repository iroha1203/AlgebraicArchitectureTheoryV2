import Formal.SHIGURE.Part6.RepairObservation.Effective.Data

/-! # Selected observations as divisibility conditions

Proposition 21.9 and Theorem 21.25, conditions for equal replies.

## Implementation notes

A returned residue is represented by any lift to the coefficient ring.
All unused entries of the reply vector may be filled arbitrarily. The
homogeneous condition is the same whether we subtract two inputs or
translate a single one.
-/

namespace SHIGURE.Correction.Effective

open Matrix
universe r j
variable {R : Type r} [CommRing R] {n p q k : ℕ} {J : Type j}

namespace Rows

variable (O : Rows R J n) (S : Finset J)

/-- Agreement with given replies on the selected labels. -/
def Matches (y : J → R) (v : Fin n → R) : Prop :=
  ∀ j ∈ S, O.m j ∣ (O.A *ᵥ v) j - y j

/-- Hidden displacements of the observation map alone. -/
def Silent (u : Fin n → R) : Prop := ∀ j ∈ S, O.m j ∣ (O.A *ᵥ u) j

/-- A vector of exact values matches its input. -/
theorem matches_self (v : Fin n → R) : O.Matches S (O.A *ᵥ v) v :=
  fun _ _ => by rw [sub_self]; exact dvd_zero _

/-- Subtracting two inputs translates agreement into homogeneity. -/
theorem matches_iff (v w : Fin n → R) :
    O.Matches S (O.A *ᵥ w) v ↔ O.Silent S (v - w) := by
  rw [Silent, Matrix.mulVec_sub]
  rfl

/-- Two inputs matching lifts of the same replies differ by a silent displacement. -/
theorem silent_of_matches {v w : Fin n → R} {y : J → R}
    (hv : O.Matches S y v) (hw : O.Matches S y w) : O.Silent S (v - w) := by
  rw [← O.matches_iff S]
  intro j hj
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hv j hj) (hw j hj)

/-- Adding a silent displacement preserves every selected observation. -/
theorem matches_add (v u : Fin n → R) (hu : O.Silent S u) :
    O.Matches S (O.A *ᵥ v) (v + u) := by
  rw [O.matches_iff S, add_sub_cancel_left]
  exact hu

/-- At modulus zero, the selected entries are the original values. -/
theorem matches_exact (h : ∀ j ∈ S, O.m j = 0) (y : J → R) (v : Fin n → R) :
    O.Matches S y v ↔ ∀ j ∈ S, (O.A *ᵥ v) j = y j := by
  unfold Matches
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [h j hj, zero_dvd_iff, sub_eq_zero]

end Rows

namespace Data

variable (P : Data R n p q k) (O : Rows R J n) (S : Finset J)

/-- The displacements in the input module hidden by every selected question. -/
def Hidden (u : Fin n → R) : Prop := u ∈ P.N ∧ O.Silent S u

/-- The direction between any two matching input representatives is hidden. -/
theorem hidden_sub {v w : Fin n → R} {y : J → R} (hv : v ∈ P.F) (hw : w ∈ P.F)
    (x : O.Matches S y v) (z : O.Matches S y w) : P.Hidden O S (v - w) := by
  refine ⟨?_, O.silent_of_matches S x z⟩
  simpa only [sub_sub_sub_cancel_right] using P.N.sub_mem hv hw

/-- A hidden displacement can be added at every point of the input family. -/
theorem add_hidden {v u : Fin n → R} (hv : v ∈ P.F) (hu : P.Hidden O S u) :
    v + u ∈ P.F ∧ O.Matches S (O.A *ᵥ v) (v + u) := by
  refine ⟨?_, O.matches_add S v u hu.2⟩
  change v + u - P.v₀ ∈ P.N
  rw [add_sub_right_comm]
  exact P.N.add_mem hv hu.1

end Data
end SHIGURE.Correction.Effective
