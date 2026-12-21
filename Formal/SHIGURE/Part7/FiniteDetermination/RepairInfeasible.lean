import Formal.SHIGURE.Part7.FiniteDetermination.RepairElimination
import Formal.SHIGURE.Part6.RepairObservation.Restore.Equation

/-! # The row output on the original correction equation (Theorem 23.2)

## Implementation notes

The failure branch of elimination returns a row in finite coordinates.
The same row, evaluated on vectors expressed in the given face coordinates,
is the functional of §21.2. Pulling it back supplies evidence on the
original face space. This uses the saved row itself and requires no second
search for an abstract separating functional.
-/

namespace SHIGURE.RepairMatrices

open Matrix Smith Correction Correction.Effective

variable {K : Type*} [Field K] [DecidableEq K] {d m : ℕ}

variable {P H Y : Type*} [AddCommGroup P] [Module K P]
  [AddCommGroup H] [Module K H] [AddCommGroup Y] [Module K Y]
  (E : Correction K P H Y) (b : H ≃ₗ[K] (Fin d → K)) (y : Y ≃ₗ[K] (Fin m → K)) (w : P)

omit [DecidableEq K] in
/-- For any input the finite correction matrix detects exactly the solvable equations (21.1).
Only the correction and relative face arrays need finite coordinates for this test. -/
theorem encode_solvable :
    E.Solvable w ↔ ∃ x, coordinateMatrix b y E.D *ᵥ x = y (E.rhs w) := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨b h, by rw [coordinateMatrix_encode, hh]⟩
  · rintro ⟨x, hx⟩
    exact ⟨b.symm x, (coordinateMatrix_eq_iff b y E.D _ _).mp hx⟩

/-- The finite row acts on the original equation by pulling back along the face chart. -/
def originalRow (ψ : Fin m → K) : Y →ₗ[K] K := (dotProductBilin K K ψ).comp y.toLinearMap

/-- A failed row kills every original correction and is nonzero on the original signed demand. -/
theorem originalRow_spec {ψ : Fin m → K}
    (h : eliminate (coordinateMatrix b y E.D) (y (E.rhs w)) = .inr ψ) :
    (originalRow y ψ).comp E.D = 0 ∧ originalRow y ψ (E.rhs w) ≠ 0 := by
  obtain ⟨hz, hn⟩ := dual_some _ _ (row_eq_dual _ h)
  exact ⟨(coordinateMatrix_kills b y E.D _).mp hz, hn⟩

/-- Theorem 23.2. On every impossible input the computed row works both in coordinates and
on the entire original face space. -/
theorem row_failure_iff :
    (¬ E.Solvable w) ↔ ∃ ψ,
      eliminate (coordinateMatrix b y E.D) (y (E.rhs w)) = .inr ψ ∧
      ψ ᵥ* coordinateMatrix b y E.D = 0 ∧ ψ ⬝ᵥ y (E.rhs w) ≠ 0 ∧
      (originalRow y ψ).comp E.D = 0 ∧ originalRow y ψ (E.rhs w) ≠ 0 := by
  rw [encode_solvable E b y, infeasible_iff]
  constructor
  · rintro ⟨ψ, h, hz, hn⟩
    exact ⟨ψ, h, hz, hn, originalRow_spec E b y w h⟩
  · rintro ⟨ψ, h, hz, hn, _⟩
    exact ⟨ψ, h, hz, hn⟩

end SHIGURE.RepairMatrices
