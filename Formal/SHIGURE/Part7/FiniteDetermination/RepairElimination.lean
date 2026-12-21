import Formal.SHIGURE.Part6.IntegerSmithNormalForm.LatticeBasis
import Formal.SHIGURE.Part6.RepairObservation.Effective.Dual
import Mathlib.Algebra.Field.Rat

/-! # Effective elimination in both directions (Theorem 23.2)

## Implementation notes

The computation uses the field strategy of §19 and the trailing rows of
§21.2. Each pivot in `Smith.Strategy.reduce` removes one row and one column.
The field strategy normalizes each nonzero entry to one, so its improvement
relation is empty. A scan of the remaining finite row indices either finds
a failed equation or leaves the free variables to choose.

The inverse on the kernel uses the trailing rows of the saved inverse
column transformation. A proof that some bases exist would give no algorithm
for extracting the unique coordinates of a supplied solution over an
infinite field. All computed outputs are ordinary vectors and matrices.
-/

namespace SHIGURE.RepairMatrices

open Matrix Smith Correction.Effective
universe u

variable {K : Type u} [Field K] [DecidableEq K] {m n : ℕ} (A : Mat K m n)

/-- The number of free coordinates left after the field pivots of Theorem 23.2. -/
abbrev nullity := n - (fieldForm A).diag.rank

/-- Explicit basis columns for the homogeneous part of the equation in Theorem 23.2. -/
def directions : Mat K n (nullity A) :=
  (fieldForm A).kernelMatrix

/-- Read the unrestricted coordinates after undoing the saved column operation. -/
def readFree : Mat K (nullity A) n :=
  Matrix.of fun i => (fieldForm A).change.right.inv (trailing (fieldForm A).diag.cols i)

/-- Theorem 23.2 returns a particular solution on the left or an actual row on the right.
The zero test scans exactly the cokernel rows computed for this matrix. -/
def eliminate (r : Fin m → K) : (Fin n → K) ⊕ (Fin m → K) :=
  match Smith.scan (fun i => (quotientMatrix A *ᵥ r) i = 0) with
  | .inl _ => .inl ((fieldForm A).solution r 0)
  | .inr i => .inr (quotientMatrix A i.val)

/-- Evaluate the affine family at any choice of free variables in Theorem 23.2. -/
def substitute (x₀ : Fin n → K) (t : Fin (nullity A) → K) : Fin n → K :=
  x₀ + directions A *ᵥ t

/-- Read coordinates from a full correction by first subtracting the particular solution. -/
def recover (x₀ x : Fin n → K) : Fin (nullity A) → K :=
  readFree A *ᵥ (x - x₀)

/-- Over the infinite effective field of rationals, the same zero row returns an origin for
zero demand and a separating row for a unit demand. -/
theorem rational_zero_row :
    (∃ x, eliminate (0 : Mat ℚ 1 1) 0 = .inl x) ∧
    ∃ ψ, eliminate (0 : Mat ℚ 1 1) 1 = .inr ψ ∧ ψ ⬝ᵥ 1 ≠ 0 := by
  constructor
  · unfold eliminate
    split
    · exact ⟨_, rfl⟩
    · rename_i i _
      exact (i.property (congrFun (Matrix.mulVec_zero _) i.val)).elim
  · unfold eliminate
    split
    · rename_i h _
      obtain ⟨x, hx⟩ := (quotientMatrix_zero_iff (0 : Mat ℚ 1 1) 1).mp (funext h)
      simp at hx
    · rename_i i _
      exact ⟨_, rfl, i.property⟩

/-- The pivot chain is bounded by the smaller matrix dimension, including empty inputs.
The recursion of §19 removes a row and a column at every extension. -/
theorem pivot_bound : (fieldForm A).diag.rank ≤ min m n :=
  le_min (fieldForm A).diag.rows (fieldForm A).diag.cols

/-- A computed kernel vector always satisfies the original homogeneous equation. -/
theorem directions_zero (t : Fin (nullity A) → K) :
    A *ᵥ (directions A *ᵥ t) = 0 :=
  ((fieldForm A).kernelMatrix_iff _).mpr ⟨t, rfl⟩

/-- The numerical columns returned by elimination form a basis of the actual mathlib kernel. -/
theorem directions_basis :
    ∃ b : Module.Basis (Fin (nullity A)) K (LinearMap.ker A.mulVecLin),
      ∀ i j, (b j).val i = directions A i j :=
  Smith.basis_of_columns _ _ (fieldForm A).kernelMatrix_injective
    (fieldForm A).kernelMatrix_iff

/-- Reading after substitution preserves every free parameter, even with zero columns.
Simplification cancels both matrix applications and leaves the parameter tuple. -/
@[simp] theorem readFree_directions (t : Fin (nullity A) → K) :
    readFree A *ᵥ (directions A *ᵥ t) = t := by
  change suffix (fieldForm A).diag.cols
    ((fieldForm A).change.right.inv *ᵥ ((fieldForm A).kernelMatrix *ᵥ t)) = t
  rw [Form.kernelMatrix_mulVec, mulVec_mulVec, Units.inv_val, Matrix.one_mulVec, suffix_assemble]

/-- Substitution after reading preserves precisely the vectors in the kernel. -/
theorem directions_readFree_iff (x : Fin n → K) :
    directions A *ᵥ (readFree A *ᵥ x) = x ↔ A *ᵥ x = 0 := by
  constructor
  · intro h
    exact ((fieldForm A).kernelMatrix_iff x).mpr ⟨_, h⟩
  · intro h
    obtain ⟨t, ht⟩ := ((fieldForm A).kernelMatrix_iff x).mp h
    change directions A *ᵥ t = x at ht
    rw [← ht, readFree_directions]

/-- Each supplied correction has unique coordinates when it is homogeneous. -/
theorem kernel_iff_existsUnique (x : Fin n → K) :
    A *ᵥ x = 0 ↔ ∃! t, directions A *ᵥ t = x := by
  constructor
  · intro h
    refine ⟨_, (directions_readFree_iff A x).mpr h, ?_⟩
    rintro t rfl
    exact (readFree_directions A t).symm
  · rintro ⟨t, rfl, _⟩
    exact directions_zero A t

/-- The affine parametrization uses the literal column sum of Theorem 23.2. -/
theorem substitute_apply (x₀ : Fin n → K) (t : Fin (nullity A) → K) (i : Fin n) :
    substitute A x₀ t i = x₀ i + ∑ j, t j * directions A i j := by
  change x₀ i + ∑ j, directions A i j * t j = _
  simp_rw [mul_comm (directions A i _)]

/-- Translating the free parameters moves a correction by the corresponding kernel vector. -/
theorem substitute_add (x₀ : Fin n → K) (t s : Fin (nullity A) → K) :
    substitute A x₀ (t + s) = substitute A x₀ t + directions A *ᵥ s := by
  rw [substitute, substitute, Matrix.mulVec_add, add_assoc]

/-- The coordinates of an affine solution are computed from the difference with the origin.
Simplification removes recovery and substitution, leaving the translation parameters. -/
@[simp] theorem recover_substitute (x₀ : Fin n → K) (t : Fin (nullity A) → K) :
    recover A x₀ (substitute A x₀ t) = t := by
  rw [recover, substitute, add_sub_cancel_left, readFree_directions]

variable {x₀ : Fin n → K} {r : Fin m → K}

/-- The substituted vectors at a solution origin are all solutions. -/
theorem substitute_solves (h₀ : A *ᵥ x₀ = r) (t : Fin (nullity A) → K) :
    A *ᵥ substitute A x₀ t = r := by
  rw [substitute, Matrix.mulVec_add, h₀, directions_zero, add_zero]

/-- The inverse recovers every solution of the original equation, on the nose. -/
theorem substitute_recover (h₀ : A *ᵥ x₀ = r) {x : Fin n → K} (hx : A *ᵥ x = r) :
    substitute A x₀ (recover A x₀ x) = x := by
  have h : A *ᵥ (x - x₀) = 0 := by rw [Matrix.mulVec_sub, h₀, hx, sub_self]
  rw [substitute, recover, (directions_readFree_iff A _).mpr h, add_sub_cancel]

/-- Theorem 23.2. The complete solution fiber in explicit coordinates, with a computable inverse. -/
def solutionCoordinates (h₀ : A *ᵥ x₀ = r) :
    (Fin (nullity A) → K) ≃ {x : Fin n → K // A *ᵥ x = r} where
  toFun t := ⟨substitute A x₀ t, substitute_solves A h₀ t⟩
  invFun x := recover A x₀ x.val
  left_inv t := recover_substitute A x₀ t
  right_inv x := Subtype.ext (substitute_recover A h₀ x.property)

/-- A left result is a particular solution obtained by zeroing the free coordinates. -/
theorem eliminate_left (h : eliminate A r = .inl x₀) :
    A *ᵥ x₀ = r ∧ x₀ = (fieldForm A).solution r 0 := by
  unfold eliminate at h
  split at h
  · rename_i hz _
    cases h
    have he := (quotientMatrix_zero_iff A r).mp (funext hz)
    exact ⟨(fieldForm A).solution_spec r (((fieldForm A).exists_iff r).mp he) 0, rfl⟩
  · contradiction

/-- Every trailing row of the saved transformation annihilates the original matrix. -/
theorem quotient_row_zero (i : Fin (m - (fieldForm A).diag.rank)) :
    quotientMatrix A i ᵥ* A = 0 := by
  funext j
  have h := LinearMap.congr_fun (functional_comp A i) (Pi.single j 1)
  change quotientMatrix A i ⬝ᵥ (A *ᵥ Pi.single j 1) = 0 at h
  rw [Matrix.mulVec_single_one] at h
  exact h

/-- Theorem 23.2. A right result gives an explicit row of the computed transformation,
annihilating the matrix but detecting the original demand. -/
theorem eliminate_right {ψ : Fin m → K} (h : eliminate A r = .inr ψ) :
    ψ ᵥ* A = 0 ∧ ψ ⬝ᵥ r ≠ 0 ∧
      ∃ i : Fin (m - (fieldForm A).diag.rank),
        ψ = (fieldForm A).change.left.val (trailing (fieldForm A).diag.rows i) := by
  unfold eliminate at h
  split at h
  · contradiction
  · rename_i i _
    cases h
    exact ⟨quotient_row_zero A i.val, i.property, i.val, rfl⟩

/-- On failure the returned row is exactly the functional selected by the dual scan of §21.2. -/
theorem row_eq_dual (A : Mat K m d) {r ψ : Fin m → K} (h : eliminate A r = .inr ψ) :
    dual A r = some (dotProductBilin K K ψ) := by
  unfold eliminate at h
  change (match Smith.scan (fun i => (quotientMatrix A *ᵥ r) i = 0) with
    | .inl _ => none
    | .inr i => some (functional A i.val)) = _
  split at h
  · contradiction
  · cases h
    exact congrArg some (LinearMap.ext fun _ => rfl)

omit [DecidableEq K] in
/-- The dual row is a directly checkable proof of infeasibility over the input field. -/
theorem no_solution_of_row {ψ : Fin m → K} (hz : ψ ᵥ* A = 0) (hn : ψ ⬝ᵥ r ≠ 0) :
    ¬ ∃ x, A *ᵥ x = r := by
  rintro ⟨x, rfl⟩
  exact hn (by rw [Matrix.dotProduct_mulVec, hz, zero_dotProduct])

/-- The absence of solutions forces the computed result to contain the separating row. -/
theorem infeasible_iff (r : Fin m → K) :
    (¬ ∃ x, A *ᵥ x = r) ↔ ∃ ψ, eliminate A r = .inr ψ ∧ ψ ᵥ* A = 0 ∧ ψ ⬝ᵥ r ≠ 0 := by
  constructor
  · intro h
    cases e : eliminate A r with
    | inl x => exact (h ⟨x, (eliminate_left A e).1⟩).elim
    | inr ψ => exact ⟨ψ, rfl, (eliminate_right A e).1, (eliminate_right A e).2.1⟩
  · rintro ⟨_, _, hz, hn⟩
    exact no_solution_of_row A hz hn

/-- Conversely every soluble input returns an origin of the computed affine parametrization. -/
theorem soluble_iff (r : Fin m → K) :
    (∃ x, A *ᵥ x = r) ↔ ∃ x₀, eliminate A r = .inl x₀ ∧ A *ᵥ x₀ = r := by
  constructor
  · intro h
    cases e : eliminate A r with
    | inl x => exact ⟨x, rfl, (eliminate_left A e).1⟩
    | inr ψ =>
      obtain ⟨hz, hn, _⟩ := eliminate_right A e
      exact (no_solution_of_row A hz hn h).elim
  · rintro ⟨x, _, h⟩
    exact ⟨x, h⟩

end SHIGURE.RepairMatrices
