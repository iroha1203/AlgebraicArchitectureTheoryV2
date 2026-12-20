import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Stacking rows of public reading matrices

Setting 20.24 and Proposition 20.26.

## Implementation notes

The matrices are formed by concatenating row families. The inverse
coordinate maps also work on arbitrary vectors, so later extraction of
shared readings is defined on the whole public codomain. In particular
no nonempty block or chosen candidate is needed for a projection.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith

universe r i
variable {R : Type r} {m n k : ℕ}

/-- Concatenate two public reading vectors. -/
def join (x : Fin m → R) (y : Fin k → R) (i : Fin (m + k)) : R :=
  Sum.elim x y (finSumFinEquiv.symm i)

/-- Extract the first block, of the prescribed length. -/
def headRows (x : Fin (m + k) → R) (i : Fin m) : R :=
  x (finSumFinEquiv (.inl i : Fin m ⊕ Fin k))

/-- Extract the second block, of the prescribed length. -/
def tailRows (x : Fin (m + k) → R) (i : Fin k) : R :=
  x (finSumFinEquiv (.inr i : Fin m ⊕ Fin k))

/-- Projection onto the first public component. -/
theorem headRows_join (x : Fin m → R) (y : Fin k → R) : headRows (join x y) = x := by
  funext i
  rw [headRows, join, Equiv.symm_apply_apply]
  rfl

/-- Projection onto the second public component. -/
theorem tailRows_join (x : Fin m → R) (y : Fin k → R) : tailRows (join x y) = y := by
  funext i
  rw [tailRows, join, Equiv.symm_apply_apply]
  rfl

/-- Equality of concatenated public readings is componentwise equality. -/
theorem join_eq_iff {x x' : Fin m → R} {y y' : Fin k → R} :
    join x y = join x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨(headRows_join x y).symm.trans ((congrArg headRows h).trans (headRows_join x' y')),
      (tailRows_join x y).symm.trans ((congrArg tailRows h).trans (tailRows_join x' y'))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Append the rows of the second matrix to those of the first. -/
def appendRows (A : Mat R m n) (B : Mat R k n) : Mat R (m + k) n :=
  Matrix.of (join (fun i => A i) (fun i => B i))

/-- The generated stacked matrix computes exactly the two intended readings. -/
theorem appendRows_mulVec [CommRing R] (A : Mat R m n) (B : Mat R k n) (x : Fin n → R) :
    appendRows A B *ᵥ x = join (A *ᵥ x) (B *ᵥ x) := by
  funext i
  change join (fun j => A j) (fun j => B j) i ⬝ᵥ x = _
  rw [join, join]
  cases finSumFinEquiv.symm i <;> rfl

variable {I : Type i} [Fintype I] [LinearOrder I] (q : I → ℕ)

/-- Stack any finite family of reading matrices acting on the same state. -/
def stackRows (A : ∀ i, Mat R (q i) n) : Mat R (size q) n :=
  Matrix.of (pack q (fun i j => A i j))

/-- The result is the tuple of observations of the common input. -/
theorem stackRows_mulVec [CommRing R] (A : ∀ i, Mat R (q i) n) (x : Fin n → R) :
    stackRows q A *ᵥ x = pack q (fun i => A i *ᵥ x) := rfl

/-- A finite family of readings can therefore be tested on the stacked
matrix, including the case of an empty family. -/
theorem stackRows_eq_iff [CommRing R] (A : ∀ i, Mat R (q i) n) (x y : Fin n → R) :
    stackRows q A *ᵥ x = stackRows q A *ᵥ y ↔ ∀ i, A i *ᵥ x = A i *ᵥ y := by
  rw [stackRows_mulVec, stackRows_mulVec, pack_eq_iff]

end SHIGURE.LocalVisibility.Affine
