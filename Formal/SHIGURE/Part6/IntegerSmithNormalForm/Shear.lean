import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform

/-! # Pivot row and column additions in Lemmas 21.24 and 19.6

## Implementation notes

The coefficients can be negative quotients for clearing a column, or supported
at a single row for introducing an entry that the pivot does not divide.
Evaluating each entry directly avoids iterating over the other rows on every
lookup. The fold identities below identify this calculation with a finite
sequence of elementary additions. The coefficient at the source is zero
because these additions affect only other rows. This keeps the source fixed
and gives the inverse by negating the coefficients. Transposition gives the
column operations with the same order of additions.
-/

namespace SHIGURE.Smith

open Matrix
universe u

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- Add multiples of row `i` with one coefficient per target row. -/
def shearRows (A : Mat R m n) (i : Fin m) (c : Fin m → R) : Mat R m n :=
  Matrix.of fun k j => A k j + c k * A i j

/-- Compute the entries used by pivot elimination from the original rows. -/
theorem shearRows_apply (A : Mat R m n) (i : Fin m) (c : Fin m → R) (k : Fin m) (j : Fin n) :
    shearRows A i c k j = A k j + c k * A i j := rfl

/-- Add multiples of column `j` using the same operation on the transpose. -/
def shearCols (A : Mat R m n) (j : Fin n) (c : Fin n → R) : Mat R m n :=
  (shearRows Aᵀ j c)ᵀ

/-- Compute the entries used by pivot elimination from the original columns. -/
theorem shearCols_apply (A : Mat R m n) (j : Fin n) (c : Fin n → R) (i : Fin m) (k : Fin n) :
    shearCols A j c i k = A i k + c k * A i j := rfl

/-- Applying the additions to the identity computes the left multiplier in (21.16). -/
theorem shearRows_one_mul (A : Mat R m n) (i : Fin m) (c : Fin m → R) :
    shearRows 1 i c * A = shearRows A i c := by
  have h : shearRows 1 i c * A = shearRows ((1 : Mat R m m) * A) i c := by
    ext k j
    simp only [Matrix.mul_apply, shearRows_apply, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  rwa [Matrix.one_mul] at h

/-- Keeping the source row fixed lets the opposite additions undo the whole step. -/
theorem shearRows_neg (A : Mat R m n) (i : Fin m) (c : Fin m → R) (h : c i = 0) :
    shearRows (shearRows A i c) i (-c) = A := by
  ext k j
  simp only [shearRows_apply, Pi.neg_apply, h, zero_mul, add_zero, neg_mul, add_neg_cancel_right]

/-- Package the pivot additions and their explicit inverse as a row unit. -/
private def shearUnit (i : Fin m) (c : Fin m → R) (h : c i = 0) : GL R m where
  val := shearRows 1 i c
  inv := shearRows 1 i (-c)
  val_inv := by
    rw [shearRows_one_mul]
    simpa only [neg_neg] using shearRows_neg (1 : Mat R m m) i (-c) (by simp [h])
  inv_val := by rw [shearRows_one_mul, shearRows_neg _ _ _ h]

/-- Record the left change of basis for row elimination in (21.16) and (19.4). -/
def Transform.shearRows (A : Mat R m n) (i : Fin m) (c : Fin m → R) (h : c i = 0) :
    Transform A (SHIGURE.Smith.shearRows A i c) :=
  Transform.rows (shearUnit i c h) (shearRows_one_mul A i c)

/-- Record the right change of basis for column elimination in (21.16) and (19.4). -/
def Transform.shearCols (A : Mat R m n) (j : Fin n) (c : Fin n → R) (h : c j = 0) :
    Transform A (SHIGURE.Smith.shearCols A j c) :=
  (Transform.shearRows Aᵀ j c h).transpose

/-- The accumulated left multiplier is obtained by updating the rows of the identity. -/
theorem Transform.shearRows_left_val (A : Mat R m n) (i : Fin m) (c : Fin m → R)
    (h : c i = 0) :
    (Transform.shearRows A i c h).left.val = SHIGURE.Smith.shearRows 1 i c := rfl

/-- Row additions leave the coordinates of unknowns unchanged in (21.16). -/
theorem Transform.shearRows_right (A : Mat R m n) (i : Fin m) (c : Fin m → R)
    (h : c i = 0) : (Transform.shearRows A i c h).right = 1 := rfl

/-- The accumulated right multiplier is obtained by updating the columns of the identity. -/
theorem Transform.shearCols_right_val (A : Mat R m n) (j : Fin n) (c : Fin n → R)
    (h : c j = 0) :
    (Transform.shearCols A j c h).right.val = SHIGURE.Smith.shearCols 1 j c := by
  change (SHIGURE.Smith.shearRows 1 j c)ᵀ = (SHIGURE.Smith.shearRows (1 : Mat R n n)ᵀ j c)ᵀ
  rw [Matrix.transpose_one]

/-- Column additions leave the right-hand side unchanged in (21.16). -/
theorem Transform.shearCols_left (A : Mat R m n) (j : Fin n) (c : Fin n → R)
    (h : c j = 0) : (Transform.shearCols A j c h).left = 1 := by
  apply Units.ext
  exact Matrix.transpose_one

/-- In a list of distinct targets each row receives its multiple at most once. -/
private theorem foldr_shearRows_apply (A : Mat R m n) (i : Fin m) (c : Fin m → R)
    (h : c i = 0) (l : List (Fin m)) (hl : l.Nodup) (k : Fin m) (j : Fin n) :
    l.foldr (fun r B => shearRows B i (Pi.single r (c r))) A k j =
      A k j + (if k ∈ l then c k else 0) * A i j := by
  induction l generalizing k with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr, hl⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, shearRows_apply, ih hl k, ih hl i]
    by_cases hk : k = r
    · subst k
      simp [hr, h]
    · simp [hk, h]

/-- The direct row update of Lemma 21.24 is a finite sequence of elementary additions. -/
theorem shearRows_eq_foldr (A : Mat R m n) (i : Fin m) (c : Fin m → R) (h : c i = 0) :
    shearRows A i c =
      (List.finRange m).foldr (fun r B => shearRows B i (Pi.single r (c r))) A := by
  ext k j
  rw [foldr_shearRows_apply A i c h _ (List.nodup_finRange m), shearRows_apply,
    if_pos (List.mem_finRange k)]

/-- The corresponding elementary column additions give the direct column update. -/
theorem shearCols_eq_foldr (A : Mat R m n) (j : Fin n) (c : Fin n → R) (h : c j = 0) :
    shearCols A j c =
      (List.finRange n).foldr (fun r B => shearCols B j (Pi.single r (c r))) A := by
  rw [shearCols, shearRows_eq_foldr _ _ _ h]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    rfl

end SHIGURE.Smith
