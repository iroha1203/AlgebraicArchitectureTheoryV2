import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Stacking rows of public reading matrices

Setting 20.24 and Proposition 20.26.

## Implementation notes

Use `Fin.append` on rows and read out each block by projecting the
inverse of `Fin.appendEquiv`. Sharing these coordinate maps with the
vector operations makes the projections total on the public codomain,
including when either block is empty. This avoids choosing a candidate
to recover the components of a public value.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith

universe r i
variable {R : Type r} {m n k : ℕ}

/-- The first projection of the inverse of mathlib's tuple concatenation. -/
def headRows (x : Fin (m + k) → R) : Fin m → R :=
  ((Fin.appendEquiv m k).symm x).1

/-- The second projection of the same inverse, for the added readings. -/
def tailRows (x : Fin (m + k) → R) : Fin k → R :=
  ((Fin.appendEquiv m k).symm x).2

/-- Projection onto the first public component. -/
theorem headRows_append (x : Fin m → R) (y : Fin k → R) :
    headRows (Fin.append x y) = x :=
  funext (Fin.append_left x y)

/-- Projection onto the second public component. -/
theorem tailRows_append (x : Fin m → R) (y : Fin k → R) :
    tailRows (Fin.append x y) = y :=
  funext (Fin.append_right x y)

/-- Equality of concatenated public readings is componentwise equality. -/
theorem append_eq_iff {x x' : Fin m → R} {y y' : Fin k → R} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  change Fin.appendEquiv m k (x, y) = Fin.appendEquiv m k (x', y') ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- Append the rows of the second matrix to those of the first. -/
def appendRows (A : Mat R m n) (B : Mat R k n) : Mat R (m + k) n :=
  Matrix.of (Fin.append A B)

/-- The generated stacked matrix computes exactly the two intended readings. -/
theorem appendRows_mulVec [CommRing R] (A : Mat R m n) (B : Mat R k n) (x : Fin n → R) :
    appendRows A B *ᵥ x = Fin.append (A *ᵥ x) (B *ᵥ x) := by
  refine funext (Fin.addCases (fun i => ?_) fun j => ?_)
  · change Fin.append A B (Fin.castAdd k i) ⬝ᵥ x = _
    rw [Fin.append_left, Fin.append_left]
    rfl
  · change Fin.append A B (Fin.natAdd m j) ⬝ᵥ x = _
    rw [Fin.append_right, Fin.append_right]
    rfl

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
