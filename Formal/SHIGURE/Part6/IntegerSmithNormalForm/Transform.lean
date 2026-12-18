import Mathlib.Data.Matrix.Mul

/-! # Invertible changes of coordinates in Lemmas 21.24 and 19.6

## Implementation notes

Both lemmas work on rectangular matrices, including empty dimensions.
A change stores two units in the actual matrix rings. Indexing it by the
source and result lets elimination use directly computed entries, avoiding
matrix multiplication at every intermediate lookup. The product of the
units still gives the multipliers of (21.16) and (19.4).
-/

namespace SHIGURE.Smith

open Matrix
universe u

/-- A matrix in fixed finite bases. -/
abbrev Mat (R : Type u) (m n : ℕ) := Matrix (Fin m) (Fin n) R

/-- The general linear group in these bases, as units of the matrix ring. -/
abbrev GL (R : Type u) [CommRing R] (m : ℕ) := (Mat R m m)ˣ

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Left and right invertible changes realizing a particular reduction. -/
structure Transform (A B : Mat R m n) where
  /-- Accumulated row operations. -/
  left : GL R m
  /-- Accumulated column operations. -/
  right : GL R n
  /-- The original matrix and its computed reduction satisfy the matrix identity. -/
  equation : left.val * A * right.val = B

namespace Transform

variable {A B C : Mat R m n}

/-- Leave both coordinate systems unchanged. -/
def refl (A : Mat R m n) : Transform A A :=
  ⟨1, 1, by simp⟩

/-- Compose successive reductions, in opposite orders on the two sides. -/
def trans (f : Transform A B) (g : Transform B C) : Transform A C where
  left := g.left * f.left
  right := f.right * g.right
  equation := by
    simp only [← g.equation, ← f.equation]
    simp only [Units.val_mul, Matrix.mul_assoc]

/-- Convert a row operation on the transpose into a column operation. -/
def transposeUnit (U : GL R m) : GL R m where
  val := U.valᵀ
  inv := U.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, U.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, U.val_inv, Matrix.transpose_one]

/-- Exchange the two axes of a rectangular reduction. -/
def transpose (f : Transform A B) : Transform Aᵀ Bᵀ where
  left := transposeUnit f.right
  right := transposeUnit f.left
  equation := by
    simp only [← f.equation, Matrix.transpose_mul, Matrix.transpose_mul]
    exact Matrix.mul_assoc _ _ _

/-- Apply a single change on the row side. -/
def rows (U : GL R m) (eq : U.val * A = B) : Transform A B :=
  ⟨U, 1, by simpa using eq⟩

/-- Apply a single change on the column side. -/
def cols (V : GL R n) (eq : A * V.val = B) : Transform A B :=
  ⟨1, V, by simpa using eq⟩

/-- An invertible change is injective on vectors in every dimension. -/
theorem mulVec_injective (U : GL R m) : Function.Injective (fun x => U.val *ᵥ x) := by
  intro x y h
  have e := congrArg (fun z => U.inv *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec] using e

/-- Equation (21.16) transports both solvability and the individual solutions. -/
theorem solve_iff (f : Transform A B) (b : Fin m → R) (y : Fin n → R) :
    A *ᵥ (f.right.val *ᵥ y) = b ↔ B *ᵥ y = f.left.val *ᵥ b := by
  simp only [← f.equation, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (mulVec_injective f.left).eq_iff.symm

/-- No solutions disappear under the change of variables h = Vy. -/
theorem all_solutions (f : Transform A B) (b : Fin m → R) (h : Fin n → R) :
    A *ᵥ h = b ↔ ∃ y, B *ᵥ y = f.left.val *ᵥ b ∧ h = f.right.val *ᵥ y := by
  constructor
  · intro hh
    have eq : f.right.val *ᵥ (f.right.inv *ᵥ h) = h := by
      rw [Matrix.mulVec_mulVec, f.right.val_inv, Matrix.one_mulVec]
    exact ⟨_, (f.solve_iff b _).mp (eq.symm ▸ hh), eq.symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact (f.solve_iff b _).mpr hy

end Transform
end SHIGURE.Smith
