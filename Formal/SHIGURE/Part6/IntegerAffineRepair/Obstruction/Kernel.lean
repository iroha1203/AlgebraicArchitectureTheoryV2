import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Hom
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Exact kernel of the integer obstruction

Theorem 21.25, vanishing of the two components of (21.17).

## Implementation notes

The tests use the original integral image, including possible failure
of divisibility on a nonzero row. We use the solvability criterion of
Lemma 21.24 and identify its trailing row test with equality to zero in
the free factor of the obstruction group.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q : ℕ} (D : Mat ℤ q p)

/-- The torsion component vanishes exactly when every computed pivot
divides the corresponding transformed coordinate. -/
theorem torsion_zero_iff (b : Fin q → ℤ) :
    torsion D b = 0 ↔
      ∀ i : Fin (rank D), (integerForm D).diag.entries i ∣ (U D *ᵥ b) (pivot D i) := by
  rw [funext_iff]
  exact forall_congr' fun i => residue_zero_iff D i _

/-- Vanishing in the free factor is the simultaneous trailing row test. -/
theorem free_zero_iff (b : Fin q → ℤ) :
    free D b = 0 ↔ ∀ i : Fin q, rank D ≤ i.val → (U D *ᵥ b) i = 0 := by
  constructor
  · intro h i hi
    let j : Fin (q - rank D) := ⟨i.val - rank D, by omega⟩
    have hj : trailing (rank_le_rows D) j = i :=
      Fin.ext (Nat.add_sub_of_le hi)
    have hz := congrFun h j
    rw [free_apply, hj] at hz
    exact hz
  · intro h
    funext i
    exact h (trailing (rank_le_rows D) i) (by simp)

/-- Theorem 21.25. An integer right-hand side is feasible precisely when
its full obstruction vanishes. -/
theorem omega_eq_zero_iff (b : Fin q → ℤ) :
    omega D b = 0 ↔ ∃ h, D *ᵥ h = b := by
  rw [omega_zero_iff_parts, torsion_zero_iff, free_zero_iff, (integerForm D).exists_iff]
  exact ((integerForm D).consistent_iff b).symm

/-- The kernel of (21.17) is the range of the original integer matrix. -/
theorem ker_omega : LinearMap.ker (omega D) = LinearMap.range D.mulVecLin := by
  ext b
  exact omega_eq_zero_iff D b

/-- Two right-hand sides have the same obstruction exactly when their
difference is an integral correction. -/
theorem omega_eq_iff (b c : Fin q → ℤ) :
    omega D b = omega D c ↔ ∃ h, D *ᵥ h = b - c := by
  rw [← omega_eq_zero_iff, map_sub, sub_eq_zero]

end SHIGURE.IntegerAffineRepair.Obstruction
