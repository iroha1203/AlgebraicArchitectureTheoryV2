import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # A change of coordinates that alters a specific entry

The two standard basis vectors are exchanged. All data are integer
matrices, so the check also includes the inverse of the change.
-/

namespace SHIGURE.Query

/-- The (0,0) reading changes under conjugation, while the trace of
the same endomorphism is unchanged. -/
theorem entry_changes :
    ∃ (g : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (M : Matrix (Fin 2) (Fin 2) ℤ),
      let N := (g : Matrix (Fin 2) (Fin 2) ℤ) * M * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) ℤ)
      N 0 0 ≠ M 0 0 ∧ N.trace = M.trace := by
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
  have hi : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  let g : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨P, P, hi, hi⟩
  refine ⟨g, !![1, 0; 0, 0], ?_, Matrix.trace_units_conj g _⟩
  change (P * !![(1 : ℤ), 0; 0, 0] * P) 0 0 ≠ 1
  simp [P, Matrix.mul_apply, Fin.sum_univ_two]

end SHIGURE.Query
