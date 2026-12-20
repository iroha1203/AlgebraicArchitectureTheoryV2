import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Field
import Formal.SHIGURE.Part6.RepairObservation.Effective.Dual
import Formal.SHIGURE.Part6.RepairObservation.Linear.Evidence
import Formal.SHIGURE.Part6.RepairObservation.Restore.Coordinates

/-! # Computing impossibility evidence in the original face space

Section 21.2, the effective assertion after Theorem 21.3.

## Implementation notes

Elimination acts on the matrix of the original differential. The input
to the row test is the full, signed affine right hand side. Pulling a
failed row back along the supplied coordinates gives a functional on the
original space. Only the correction and residual need finite coordinates.
An effective zero test suffices for all comparisons of field elements.
-/

namespace SHIGURE.Correction

open Effective LocalVisibility.Affine Module
variable {k V H Y : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  {d t : ℕ} (E : Correction k V H Y) (b : H ≃ₗ[k] (Fin d → k))
  (c : Y ≃ₗ[k] (Fin t → k)) (zero : ∀ x : k, Decidable (x = 0)) (v : V)

/-- Scan the computed left kernel and return a failed row on the
original residual module, if there is one. -/
def computedDual : Option (Dual k Y) :=
  letI := eqOfZeroTest zero
  (Effective.dual (coordinateMatrix b c E.D) (c (E.rhs v))).map
    fun ψ => ψ.comp c.toLinearMap

/-- The row search returns no certificate exactly for solvable inputs. -/
theorem computedDual_none_iff :
    E.computedDual b c zero v = none ↔ E.Solvable v := by
  letI := eqOfZeroTest zero
  rw [computedDual, Option.map_eq_none_iff, dual_none_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨b.symm x, (coordinateMatrix_eq_iff b c E.D x _).mp hx⟩
  · rintro ⟨h, hh⟩
    exact ⟨b h, by rw [coordinateMatrix_encode, hh]⟩

/-- A returned row satisfies both dual conditions of Theorem 21.3. -/
theorem computedDual_some {ψ} (h : E.computedDual b c zero v = some ψ) :
    ψ.comp E.D = 0 ∧ ψ (E.rhs v) ≠ 0 := by
  letI := eqOfZeroTest zero
  rw [computedDual, Option.map_eq_some_iff] at h
  obtain ⟨χ, hx, rfl⟩ := h
  obtain ⟨hz, hn⟩ := dual_some _ _ hx
  exact ⟨(coordinateMatrix_kills b c E.D χ).mp hz, hn⟩

/-- Section 21.2. Every impossible input yields an explicit certificate
via the computed row operations, and conversely. -/
theorem impossible_iff_computed :
    ¬ E.Solvable v ↔
      ∃ ψ, E.computedDual b c zero v = some ψ ∧ ψ.comp E.D = 0 ∧ ψ (E.rhs v) ≠ 0 := by
  constructor
  · intro bad
    cases h : E.computedDual b c zero v with
    | none => exact (bad ((E.computedDual_none_iff b c zero v).mp h)).elim
    | some ψ => exact ⟨ψ, rfl, E.computedDual_some b c zero v h⟩
  · rintro ⟨ψ, _, hz, hn⟩
    exact (E.impossible_iff v).mpr ⟨ψ, hz, hn⟩

end SHIGURE.Correction
