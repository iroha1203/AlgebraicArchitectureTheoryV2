import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Operations

/-! # Free charts with only the chosen changes retained (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

/-- Set every variable outside S to zero, using the original polynomial
ring as codomain to compare coefficients directly. -/
def retain (k : Type u) [CommRing k] (S : Finset σ) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k := by
  classical
  exact aeval fun i => if i ∈ S then X i else 0

/-- A selected variable remains a free parameter. -/
theorem retain_of_mem (S : Finset σ) {i : σ} (h : i ∈ S) : retain k S (X i) = X i := by
  classical
  rw [retain, aeval_X, if_pos h]

/-- Unselected variables take their unchanged values. -/
theorem retain_of_notMem (S : Finset σ) {i : σ} (h : i ∉ S) : retain k S (X i) = 0 := by
  classical
  rw [retain, aeval_X, if_neg h]

/-- The actual polynomial ring on S maps back to the original polynomial
ring by renaming its variables along the inclusion. -/
theorem retain_eq (S : Finset σ) :
    retain k S = (rename (fun i : S => (i : σ))).comp (killCompl Subtype.val_injective) := by
  classical
  apply algHom_ext
  intro i
  rw [AlgHom.comp_apply]
  by_cases h : i ∈ S
  · let j : S := ⟨i,h⟩
    have e : killCompl (R := k) (Subtype.val_injective (p := (· ∈ S))) (X i) = X j := by
      simpa only [rename_X] using killCompl_rename_app
        (Subtype.val_injective (p := (· ∈ S))) (X j : MvPolynomial S k)
    rw [retain_of_mem S h, e, rename_X]
  · rw [retain_of_notMem S h, killCompl, aeval_X, dif_neg, map_zero]
    rintro ⟨⟨j,hj⟩, rfl⟩
    exact h hj

/-- Re-embedding into the original ring detects precisely the same
polynomial identities as restriction to the smaller free chart. -/
theorem retain_eq_zero (S : Finset σ) (p : MvPolynomial σ k) :
    retain k S p = 0 ↔ killCompl (Subtype.val_injective (p := (· ∈ S))) p = 0 := by
  rw [retain_eq, AlgHom.comp_apply]
  exact map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)

end SHIGURE.PartialChange
