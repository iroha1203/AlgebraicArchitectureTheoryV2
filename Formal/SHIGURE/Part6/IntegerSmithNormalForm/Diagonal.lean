import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Border
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Pivot

/-! # The diagonal in (21.16) and (19.4)

## Implementation notes

The recursive construction returns the length and entries of the divisibility
chain, so the solution formulas can index them directly. A square
`Matrix.diagonal` alone would lose the distinct row and column bounds.
We compare the underlying natural indices in the rectangular case and recover
`Matrix.diagonal` for square matrices. The zero case takes the empty chain
even if one or both dimensions vanish.
-/

namespace SHIGURE.Smith

universe u
variable {R : Type u} [CommRing R] {m n : ℕ}

/-- The right-hand side of (21.16) and (19.4), indexed by the computed matrix. -/
structure Diagonal (D : Arithmetic R) (A : Mat R m n) where
  /-- Number of nonzero factors. -/
  rank : ℕ
  /-- Every factor has a row. -/
  rows : rank ≤ m
  /-- Every factor has a column. -/
  cols : rank ≤ n
  /-- The factors before zero padding. -/
  entries : Fin rank → R
  /-- Normalized factors, positive in Lemma 21.24. -/
  normal : ∀ i, D.normal (entries i)
  /-- Each factor divides every subsequent one. -/
  chain : ∀ i j, i ≤ j → entries i ∣ entries j
  /-- The diagonal entry formula, including all zero rows and columns. -/
  apply : ∀ i j, A i j = if i.val = j.val then
    (if h : i.val < rank then entries ⟨i.val, h⟩ else 0) else 0

namespace Diagonal

variable {D : Arithmetic R} {A : Mat R m n}

/-- Read a factor of the chain from the corresponding matrix entry. -/
theorem apply_castLE (f : Diagonal D A) (i : Fin f.rank) :
    A (i.castLE f.rows) (i.castLE f.cols) = f.entries i := by
  rw [f.apply]
  simp [i.isLt]

/-- The normalization in both lemmas excludes zero among the first `rank` terms. -/
theorem entry_ne_zero (f : Diagonal D A) (i : Fin f.rank) : f.entries i ≠ 0 :=
  D.nonzero _ (f.normal i)

/-- For square matrices the padded chain gives mathlib's diagonal matrix. -/
theorem eq_diagonal {B : Mat R n n} (f : Diagonal D B) :
    B = Matrix.diagonal fun i => if h : i.val < f.rank then f.entries ⟨i.val, h⟩ else 0 := by
  ext i j
  simp only [f.apply, Matrix.diagonal_apply, Fin.ext_iff]

/-- A nonzero off-diagonal coefficient rules out either diagonal presentation. -/
theorem isEmpty_of_ne_zero (D : Arithmetic R) {i : Fin m} {j : Fin n}
    (hij : i.val ≠ j.val) (h : A i j ≠ 0) : IsEmpty (Diagonal D A) :=
  ⟨fun f => h ((f.apply i j).trans (if_neg hij))⟩

/-- End the induction of Lemmas 21.24 and 19.6 at a zero matrix of any shape. -/
@[simps rank] def zero (D : Arithmetic R) (m n : ℕ) : Diagonal D (0 : Mat R m n) where
  rank := 0
  rows := Nat.zero_le _
  cols := Nat.zero_le _
  entries := Fin.elim0
  normal := fun i => Fin.elim0 i
  chain := fun i => Fin.elim0 i
  apply := by intros; simp

/-- Prepend the normalized pivot of Lemmas 21.24 and 19.6. Divisibility of the
remaining block survives the recursive row and column operations. -/
@[simps rank entries] def cons (f : Diagonal D A) (a : R) (ha : D.normal a)
    (hd : ∀ i j, a ∣ A i j) : Diagonal D (border a A) where
  rank := f.rank + 1
  rows := Nat.succ_le_succ f.rows
  cols := Nat.succ_le_succ f.cols
  entries := Fin.cases a f.entries
  normal := by
    intro i
    cases i using Fin.cases
    · exact ha
    · exact f.normal _
  chain := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact dvd_refl a
    · rename_i j
      change a ∣ f.entries j
      rw [← f.apply_castLE]
      exact hd _ _
    · exact False.elim (Nat.not_succ_le_zero _ h)
    · exact f.chain _ _ (Nat.le_of_succ_le_succ h)
  apply := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rfl
    · rfl
    · rename_i i j
      by_cases h : i.val < f.rank <;> simp [f.apply, h]

end Diagonal
end SHIGURE.Smith
