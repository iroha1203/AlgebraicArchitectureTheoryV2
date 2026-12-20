import Formal.SHIGURE.Part6.RepairObservation.Effective.Rows
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Pivot

/-! # Exact auxiliary variables for residue observations

Theorem 21.25, conversion of a mixed family to one linear system.

## Implementation notes

The extra unknowns have diagonal coefficients. A zero coefficient
retains an exact equation. The quotient operation provided by the
reduction proves the converse on each divisible entry, including
the case of a zero modulus and a zero difference.
-/

namespace SHIGURE.Correction.Effective.Rows

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] {n : ℕ} {J : Type j} [LinearOrder J]
variable (O : Rows R J n) (S : Finset J) (σ : Strategy R)

/-- A particular slack vector for an observation difference. -/
def slack (x : Fin S.card → R) (i : Fin S.card) : R :=
  σ.quot (x i) (restrict S O.m i)

/-- Divisibility is equivalent to membership in the diagonal image. -/
theorem moduli_iff (σ : Strategy R) (x : Fin S.card → R) :
    (∀ i, restrict S O.m i ∣ x i) ↔ ∃ w, O.moduli S *ᵥ w = x := by
  constructor
  · intro h
    refine ⟨O.slack S σ x, ?_⟩
    funext i
    rw [moduli, Matrix.mulVec_diagonal, mul_comm]
    exact σ.exact_mul _ _ (h i)
  · rintro ⟨w, rfl⟩ i
    rw [moduli, Matrix.mulVec_diagonal]
    exact dvd_mul_right _ _

/-- Every matching input lifts to the slack system and every lifted
solution represents a matching input. -/
theorem matches_slack_iff (σ : Strategy R) (y : J → R) (v : Fin n → R) :
    O.Matches S y v ↔
      ∃ w, O.matrix S *ᵥ v - O.moduli S *ᵥ w = restrict S y := by
  rw [matches_selected_iff, O.moduli_iff S σ]
  exact exists_congr fun w => by
    rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]

/-- In particular the homogeneous equations describe the observable kernel. -/
theorem silent_slack_iff (σ : Strategy R) (u : Fin n → R) :
    O.Silent S u ↔ ∃ w, O.matrix S *ᵥ u - O.moduli S *ᵥ w = 0 := by
  simpa only [Rows.Matches, Rows.Silent, Pi.zero_apply, sub_zero,
    show restrict S (0 : J → R) = 0 from rfl] using O.matches_slack_iff S σ 0 u

end SHIGURE.Correction.Effective.Rows
