import Formal.SHIGURE.Part6.OverwritePareto.Choice.Selection
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Solve
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.IntegerPivot
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.FieldPivot
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Simultaneous affine equations on an observation fiber

## Implementation notes

Theorem 21.34(2) uses a single vector of unknowns for all inputs in
the fiber. Row indices in the stacked matrix encode a table position
and an equation number. Only the row count is multiplied, leaving the
number of unknowns unchanged. We use the integer reduction of Lemma
21.24 and field elimination of Lemma 19.6, including zero rows and
zero dimensions.
-/

namespace SHIGURE.Overwrite.Choice

open Matrix Smith

universe u e r
variable {U : Type u} {E : Type e} {R : Type r}

/-- Theorem 21.34(2). Each edge set has a finite affine repair system.
Its entries can be evaluated on the input table. -/
structure Equations (U : Type u) (E : Type e) (R : Type r) where
  /-- Number of scalar law equations. -/
  rows : E → ℕ
  /-- Number of scalar replacement coordinates. -/
  cols : E → ℕ
  /-- Coefficients of the unknown concrete replacement. -/
  matrix : ∀ k, U → Mat R (rows k) (cols k)
  /-- The prescribed right-hand side on a table row. -/
  rhs : ∀ k, U → Fin (rows k) → R

namespace Equations

variable (T : Equations U E R)

/-- Theorem 21.34(2). Concatenate the matrices vertically. -/
def stack (k : E) (xs : List U) : Mat R (xs.length * T.rows k) (T.cols k) :=
  fun i => T.matrix k (xs.get (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- Concatenate right-hand sides in the same row order. -/
def target (k : E) (xs : List U) : Fin (xs.length * T.rows k) → R :=
  fun i => T.rhs k (xs.get (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

variable [CommRing R]

/-- Equation (21.20) at one given input. -/
def law (k : E) (x : U) (a : Fin (T.cols k) → R) : Prop :=
  T.matrix k x *ᵥ a = T.rhs k x

/-- Equation (21.20) with the explicitly supplied coefficients of (21.19). -/
def ofAffine {m n : E → ℕ} {l : ℕ} (D : ∀ k, Mat R (m k) (n k))
    (b : ∀ k, Fin (m k) → R) (B : ∀ k, Mat R (m k) l) (input : U → Fin l → R) :
    Equations U E R where
  rows := m
  cols := n
  matrix k _ := D k
  rhs k x := b k + B k *ᵥ input x

/-- The finite table built from affine data tests exactly the required
equations with the original signs and the same coefficient vector. -/
theorem law_ofAffine_iff {m n : E → ℕ} {l : ℕ} (D : ∀ k, Mat R (m k) (n k))
    (b : ∀ k, Fin (m k) → R) (B : ∀ k, Mat R (m k) l) (input : U → Fin l → R)
    (k : E) (x : U) (a : Fin (n k) → R) :
    (ofAffine D b B input).law k x a ↔ D k *ᵥ a = b k + B k *ᵥ input x := Iff.rfl

/-- Theorem 21.34(2). A stacked solution is exactly one common vector
satisfying every repair equation at every row of the observation fiber. -/
theorem stack_iff (k : E) (xs : List U) (a : Fin (T.cols k) → R) :
    T.stack k xs *ᵥ a = T.target k xs ↔ ∀ x ∈ xs, T.law k x a := by
  constructor
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    funext j
    have hj := congrFun h (finProdFinEquiv (i, j))
    simpa only [mulVec, stack, target, Equiv.symm_apply_apply] using hj
  · intro h
    funext j
    let ij : Fin xs.length × Fin (T.rows k) := finProdFinEquiv.symm j
    exact congrFun (h (xs.get ij.1) (List.get_mem xs ij.1)) ij.2

variable [IsDomain R] [DecidableEq R]

/-- Theorem 21.34(2). Reduce the full stacked matrix once for this list. -/
def simultaneous (D : Strategy R) : SystemSolver U (fun k => Fin (T.cols k) → R) :=
  fun k xs => (D.reduce (T.stack k xs)).solve (T.target k xs)

/-- Both tests of exactness follow from the row equations and the
reduction of their common matrix. -/
theorem simultaneous_spec (D : Strategy R) : SolvesSystems T.law (T.simultaneous D) where
  none_iff k xs := by
    rw [simultaneous, Form.solve_none_iff]
    exact not_congr (exists_congr (T.stack_iff k xs))
  sound k xs a h :=
    (T.stack_iff k xs a).mp ((D.reduce (T.stack k xs)).solve_some _ h)

end Equations

/-- Theorem 21.34(2). The integer solver uses the Smith reduction of Lemma 21.24. -/
def integerSolver (T : Equations U E ℤ) : SystemSolver U (fun k => Fin (T.cols k) → ℤ) :=
  T.simultaneous integerStrategy

/-- Theorem 21.34(2). The integer test is sound and complete on every list. -/
theorem integerSolver_spec (T : Equations U E ℤ) : SolvesSystems T.law (integerSolver T) :=
  T.simultaneous_spec integerStrategy

/-- Theorem 21.34(2). Over an effective field use the elimination of Lemma 19.6. -/
def fieldSolver [Field R] [DecidableEq R] (T : Equations U E R) :
    SystemSolver U (fun k => Fin (T.cols k) → R) :=
  T.simultaneous (fieldStrategy R)

/-- Theorem 21.34(2). The field computation decides the original simultaneous system. -/
theorem fieldSolver_spec [Field R] [DecidableEq R] (T : Equations U E R) :
    SolvesSystems T.law (fieldSolver T) :=
  T.simultaneous_spec (fieldStrategy R)

end SHIGURE.Overwrite.Choice
