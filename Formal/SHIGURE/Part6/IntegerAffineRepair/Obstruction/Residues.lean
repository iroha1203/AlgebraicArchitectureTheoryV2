import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Free
import Mathlib.Data.Fintype.Pi

/-! # Finite residue readings of integer inputs

Theorem 21.25, the observation and decision when the free part vanishes.

## Implementation notes

Only residues of the integer linear forms `UBv` are observed. The known
constant is added to the observed values inside the decision. The moduli
are positive by Lemma 21.24. Thus the finite range and equality test need
no boundedness hypothesis on the input lattice.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q n : ℕ} (D : Mat ℤ q p)

/-- An explicit finite type structure for all possible tuples of residues. -/
def residueFintype : Fintype (Residues D) :=
  letI : ∀ i, NeZero (modulus D i) := fun i => ⟨(modulus_pos D i).ne'⟩
  inferInstance

/-- The observation space in this branch of Theorem 21.25 is finite. -/
theorem finite_residues : Finite (Residues D) :=
  letI := residueFintype D
  inferInstance

variable (B : Mat ℤ q n) (b₀ : Fin q → ℤ)

/-- The finite family of residue observations, independent of the known offset. -/
def residueReading : (Fin n → ℤ) →ₗ[ℤ] Residues D :=
  (torsion D).comp B.mulVecLin

/-- The observation at pivot `i` is exactly the indicated row of `UBv`
reduced modulo the corresponding positive pivot. -/
theorem residueReading_apply (v : Fin n → ℤ) (i : Fin (rank D)) :
    residueReading D B v i = (((U D * B) *ᵥ v) (pivot D i) : ZMod (modulus D i)) := by
  change torsion D (B *ᵥ v) i = _
  rw [torsion_apply, Matrix.mulVec_mulVec]

/-- The torsion obstruction is the sum of the known and observed parts. -/
theorem torsion_rhs (v : Fin n → ℤ) :
    torsion D (b₀ + B *ᵥ v) = torsion D b₀ + residueReading D B v :=
  map_add _ _ _

/-- Add the known constants in their finite cyclic groups, then test zero. -/
def passes (y : Residues D) : Bool := decide (torsion D b₀ + y = 0)

/-- Coordinate form of the observation-only test, including the case
of an empty list of moduli. -/
theorem passes_iff (y : Residues D) :
    passes D b₀ y = true ↔
      ∀ i, ((U D *ᵥ b₀) (pivot D i) : ZMod (modulus D i)) + y i = 0 := by
  rw [passes, decide_eq_true_eq, funext_iff]
  exact Iff.rfl

/-- The two obstructions of Theorem 21.25, with the torsion component
already computed from the finite observations. -/
theorem feasible_iff_passes_and_free (v : Fin n → ℤ) :
    (∃ h, D *ᵥ h = b₀ + B *ᵥ v) ↔
      passes D b₀ (residueReading D B v) = true ∧ free D (b₀ + B *ᵥ v) = 0 := by
  rw [← omega_eq_zero_iff, omega_zero_iff_parts, torsion_rhs, passes, decide_eq_true_eq]

/-- Theorem 21.25. With vanishing free coordinates the finite residue
test alone gives the correct decision at the unknown input. -/
theorem passes_iff_feasible (v : Fin n → ℤ) (hf : free D (b₀ + B *ᵥ v) = 0) :
    passes D b₀ (residueReading D B v) = true ↔ ∃ h, D *ᵥ h = b₀ + B *ᵥ v := by
  rw [feasible_iff_passes_and_free, and_iff_left hf]

end SHIGURE.IntegerAffineRepair.Obstruction
