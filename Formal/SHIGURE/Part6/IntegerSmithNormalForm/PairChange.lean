import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform
import Mathlib.Tactic.Ring

/-! # Two-row changes in Lemma 19.6

## Implementation notes

The Bézout step acts on two chosen rows of a rectangular matrix. Computing
each entry directly avoids a full dot product at every pivot lookup.
Applying the same operation to the identity gives the left multiplier
in (19.4). Its inverse uses the two-by-two adjugate, so this step needs
only ring operations and no algorithm for inverting matrices.
-/

namespace SHIGURE.Smith

universe u

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Apply the two linear combinations of Lemma 19.6 simultaneously.
The first clause takes precedence on coincident indices. -/
def pairRows (A : Mat R m n) (i j : Fin m) (a b c d : R) : Mat R m n :=
  Matrix.of fun r k =>
    if r = i then a * A i k + b * A j k
    else if r = j then c * A i k + d * A j k
    else A r k

variable {A : Mat R m n} {i j r : Fin m} {a b c d : R} {k : Fin n}

/-- Normalize a pivot entry of `pairRows` to the first linear combination. -/
@[simp] theorem pairRows_left :
    pairRows A i j a b c d i k = a * A i k + b * A j k := by
  simp [pairRows]

/-- On a distinct second row, normalize `pairRows` to the clearing combination. -/
@[simp] theorem pairRows_right (hne : i ≠ j) :
    pairRows A i j a b c d j k = c * A i k + d * A j k := by
  simp [pairRows, hne.symm]

/-- Normalize entries outside the two rows of `pairRows` to their original values. -/
@[simp] theorem pairRows_of_ne (hri : r ≠ i) (hrj : r ≠ j) :
    pairRows A i j a b c d r k = A r k := by
  simp [pairRows, hri, hrj]

/-- Distributivity identifies the direct computation with the left action in (19.4). -/
theorem pairRows_one_mul (A : Mat R m n) (i j : Fin m) (a b c d : R) :
    pairRows (1 : Mat R m m) i j a b c d * A = pairRows A i j a b c d := by
  suffices ∀ B : Mat R m m, pairRows B i j a b c d * A = pairRows (B * A) i j a b c d by
    simpa only [Matrix.one_mul] using this 1
  intro B
  ext r k
  simp only [Matrix.mul_apply, pairRows, Matrix.of_apply]
  split_ifs <;> simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- The adjugate on the selected rows cancels the determinant-one block
produced by the Bézout coefficients in Lemma 19.6. -/
private theorem pairRows_adjugate (A : Mat R m n) (hne : i ≠ j) (h : a * d - b * c = 1) :
    pairRows (pairRows A i j d (-b) (-c) a) i j a b c d = A := by
  ext r k
  by_cases hri : r = i
  · subst r
    simp only [pairRows_left, pairRows_right hne]
    calc
      _ = (a * d - b * c) * A i k := by ring
      _ = A i k := by rw [h, one_mul]
  by_cases hrj : r = j
  · subst r
    simp only [pairRows_left, pairRows_right hne]
    calc
      _ = (a * d - b * c) * A j k := by ring
      _ = A j k := by rw [h, one_mul]
  rw [pairRows_of_ne hri hrj, pairRows_of_ne hri hrj]

/-- A determinant-one block on two distinct rows gives an invertible
step of (19.4), with the inverse recorded for subsequent solution recovery. -/
def Transform.pairRows (A : Mat R m n) (i j : Fin m) (a b c d : R)
    (hne : i ≠ j) (h : a * d - b * c = 1) :
    Transform A (SHIGURE.Smith.pairRows A i j a b c d) :=
  Transform.rows
    { val := SHIGURE.Smith.pairRows 1 i j a b c d
      inv := SHIGURE.Smith.pairRows 1 i j d (-b) (-c) a
      val_inv := by rw [pairRows_one_mul, pairRows_adjugate _ hne h]
      inv_val := by
        rw [pairRows_one_mul]
        have h' : d * a - (-b) * (-c) = 1 := by rw [neg_mul_neg, mul_comm d, h]
        simpa only [neg_neg] using pairRows_adjugate (1 : Mat R m m) hne h' }
    (pairRows_one_mul A i j a b c d)

end SHIGURE.Smith
