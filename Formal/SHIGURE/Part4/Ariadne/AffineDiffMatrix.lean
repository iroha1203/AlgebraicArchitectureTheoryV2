import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Matrices obtained by individual cell tests in Theorem 11.13

## Implementation notes

Work on ordinary functions with values in the input vector space.
Rows and columns remember both the cell name and the basis index.
The evaluator need not be bundled as a linear map. We prove the
matrix comparison by pointwise agreement with the actual linear
differential in these coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
universe u v w t r s i
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {ι : Type i} (b : Module.Basis ι k A)
variable {X : Type w} {Y : Type t} [Fintype X] [Fintype Y]

/-- Standard basis, with one copy of the given basis at each cell. -/
def cellsBasis (X : Type w) [Fintype X] : Module.Basis (Σ _ : X, ι) k (X → A) :=
  Pi.basis fun _ => b

/-- Reading the matrix of a table evaluator requires one run
per source cell and basis vector. -/
def tests [DecidableEq X] (f : (X → A) → Y → A) :
    Matrix (Σ _ : Y, ι) (Σ _ : X, ι) k :=
  Matrix.of fun i j => b.repr (f (Pi.single j.1 (b j.2)) i.1) i.2

variable [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- These tests give all entries of the actual matrix when the
evaluator realizes the linear operation. -/
theorem tests_eq (f : (X → A) → Y → A) (d : (X → A) →ₗ[k] (Y → A))
    (h : ∀ a, f a = d a) :
    tests b f = LinearMap.toMatrix (cellsBasis b X) (cellsBasis b Y) d := by
  ext i j
  rw [LinearMap.toMatrix_apply, cellsBasis, cellsBasis, Pi.basis_apply, Pi.basis_repr]
  exact congrArg (fun a : Y → A => b.repr (a i.1) i.2) (h _)

/-- Applying the computed matrix recovers the map on arbitrary cochains. -/
theorem tests_toLin (f : (X → A) → Y → A) (d : (X → A) →ₗ[k] (Y → A))
    (h : ∀ a, f a = d a) :
    Matrix.toLin (cellsBasis b X) (cellsBasis b Y) (tests b f) = d := by
  rw [tests_eq b f d h, Matrix.toLin_toMatrix]

end SHIGURE.Ariadne.AffineTower
