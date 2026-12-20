import Formal.SHIGURE.Part6.RepairObservation.Plans.Exact
import Formal.SHIGURE.Part6.LocalVisibilityGluing.FieldElimination

/-! # Eliminating only input parameters for exact observations

Theorem 21.34, first class of inputs over a field.

## Implementation notes

For exact rows the diagonal block of moduli is zero. Drop the
corresponding variables before applying the existing kernel test of
Theorem 20.19. On parameter vectors it compares the selected rows
times the direction matrix T with B times T. In particular neither
full column rank of T nor independence of the questions is needed.
Store the selected coefficients before reducing them, since T can
itself be a product obtained by solving the known equations.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith LocalVisibility

universe u j
variable {K : Type u} [Field K] {n p q k : ℕ} {J : Type j} [LinearOrder J]
  (P : Data K n p q k) (A : Matrix J (Fin n) K) (S : Finset J)

/-- View a stored array of rows as a matrix. -/
private def rowMatrix {l m : ℕ} (a : Vector (Vector K m) l) : Mat K l m :=
  Matrix.of fun i j => a[i][j]

/-- Store the coefficients of the exact equations on input parameters. -/
def exactMatrix : Mat K S.card k :=
  let M := (linearRows A).matrix S * P.T
  rowMatrix (Vector.ofFn fun i => Vector.ofFn (M i))

/-- The stored matrix uses precisely the selected equations. -/
theorem exactMatrix_eq : P.exactMatrix A S = (linearRows A).matrix S * P.T := by
  ext i j
  simp [exactMatrix, rowMatrix]

/-- The matrix kernel describes silence of the corresponding input direction. -/
theorem exactMatrix_zero_iff (t : Fin k → K) :
    P.exactMatrix A S *ᵥ t = 0 ↔ (linearRows A).Silent S (P.T *ᵥ t) := by
  rw [exactMatrix_eq, ← Matrix.mulVec_mulVec, Rows.matrix_mulVec, funext_iff]
  simp only [Rows.Silent, linearRows, Pi.zero_apply, zero_dvd_iff]
  exact Rows.forall_iff S (fun j => (A *ᵥ (P.T *ᵥ t)) j = 0)

variable [DecidableEq K]

/-- A parameter displacement invisible to the exact questions but
changing the required right hand side, when such a displacement exists. -/
def exactDirection : Option (Fin k → K) :=
  kernelViolation (fieldStrategy K) (P.exactMatrix A S) (P.B * P.T)

/-- The smaller matrix gives the same test on all original directions
as the numerical scan of Proposition 21.9. -/
theorem exactDirection_none_iff :
    P.exactDirection A S = none ↔ ∀ u, P.Hidden (linearRows A) S u → P.E.B u = 0 := by
  rw [exactDirection, kernelViolation_none_iff]
  simp only [exactMatrix_zero_iff, ← Matrix.mulVec_mulVec]
  constructor
  · intro h u hu
    obtain ⟨t, rfl⟩ := (P.mem_N_iff u).mp hu.1
    exact h t hu.2
  · exact fun h t ht => h _ ⟨(P.mem_N_iff _).mpr ⟨t, rfl⟩, ht⟩

/-- A rejected schedule supplies a genuine direction in input coordinates. -/
theorem exactDirection_some {t} (h : P.exactDirection A S = some t) :
    P.Hidden (linearRows A) S (P.T *ᵥ t) ∧ P.E.B (P.T *ᵥ t) ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := kernelViolation_some _ _ _ h
  rw [← Matrix.mulVec_mulVec] at h₂
  exact ⟨⟨(P.mem_N_iff _).mpr ⟨t, rfl⟩, (P.exactMatrix_zero_iff A S t).mp h₁⟩, h₂⟩

end SHIGURE.Correction.Effective.Data
