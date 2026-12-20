import Formal.SHIGURE.Part6.RepairObservation.Effective.Known
import Formal.SHIGURE.Part6.RepairObservation.Effective.Representative

/-! # Representative calculation for a known fiber

Proposition 21.9, ordinary linear questions.

## Implementation notes

Every row is exact, so all the slack coefficients vanish. The result
of the shared solver therefore satisfies the original known rows and
every selected equation. The unused reply entries remain arbitrary.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith
universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ} {J : Type j}
variable (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
variable (L : Mat K l n) (s : Fin l → K)
variable (A : Matrix J (Fin n) K) (S : Finset J)

/-- The field questions as a family with zero moduli. -/
def linearRows : Rows K J n := ⟨A, 0⟩

/-- In the affine description the hidden vectors are exactly those
in the known kernel killed by all selected ordinary questions. -/
theorem known_hidden_iff {P} (h : known D B b L s = some P) (u) :
    P.Hidden (linearRows A) S u ↔ L *ᵥ u = 0 ∧ ∀ j ∈ S, (A *ᵥ u) j = 0 := by
  rw [Data.Hidden, (known_some _ _ _ _ _ h).2.2.2.1]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Rows.Silent, linearRows,
    Pi.zero_apply, zero_dvd_iff]

variable [LinearOrder J] (y : J → K)

/-- The inhomogeneous system is inconsistent precisely when no input
satisfies the original known and selected equations. -/
theorem known_representative_none_iff {P} (h : known D B b L s = some P) :
    P.representative (fieldStrategy K) (linearRows A) S y = none ↔
      ¬ ∃ v, L *ᵥ v = s ∧ ∀ j ∈ S, (A *ᵥ v) j = y j := by
  rw [P.representative_none_iff, (known_some _ _ _ _ _ h).2.2.2.2]
  exact not_congr (exists_congr fun _ => and_congr_right fun _ =>
    (linearRows A).matches_exact S (fun _ _ => rfl) y _)

/-- The executed third stage provides a representative of those very equations. -/
theorem known_representative_some {P} (h : known D B b L s = some P)
    {v} (hv : P.representative (fieldStrategy K) (linearRows A) S y = some v) :
    L *ᵥ v = s ∧ ∀ j ∈ S, (A *ᵥ v) j = y j := by
  obtain ⟨hf, hm⟩ := P.representative_some _ _ _ _ hv
  rw [(known_some _ _ _ _ _ h).2.2.2.2] at hf
  exact ⟨hf, ((linearRows A).matches_exact S (fun _ _ => rfl) _ _).mp hm⟩

end SHIGURE.Correction.Effective
