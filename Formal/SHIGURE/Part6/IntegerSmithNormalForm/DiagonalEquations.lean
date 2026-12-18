import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Diagonal

/-! # Diagonal equations in Lemma 21.24 and Theorem 19.7

## Implementation notes

The right-hand side here is already in the coordinates of (21.16) or (19.4).
Using `Fin f.rank` with separate row and column inclusions keeps the rectangular
matrix intact, including empty dimensions. Splitting the vectors into blocks
would require reindexing the output of `Transform.solve_iff`. The row equations
use only the ring operations. The domain assumption enters when a nonzero
factor must determine its coordinate uniquely.
-/

namespace SHIGURE.Smith.Diagonal

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ} {D : Arithmetic R} {A : Mat R m n}
  (f : Diagonal D A)

/-- In a row indexed by a factor of (19.4) or (21.16), the diagonal entry
alone contributes to the matrix-vector product. -/
theorem mulVec_head (y : Fin n → R) (i : Fin f.rank) :
    (A *ᵥ y) (i.castLE f.rows) = f.entries i * y (i.castLE f.cols) := by
  change ∑ j, A (i.castLE f.rows) j * y j = _
  rw [Finset.sum_eq_single_of_mem (i.castLE f.cols) (Finset.mem_univ _)]
  · rw [f.apply_castLE]
  · intro j _ hj
    have h : (i.castLE f.rows).val ≠ j.val := fun e => hj (Fin.ext e.symm)
    rw [f.apply, if_neg h, zero_mul]

/-- The padded rows of (19.4) and (21.16) give the zero-row test even when
the diagonal has no nonzero entries. -/
theorem mulVec_zero_row (y : Fin n → R) (i : Fin m) (h : f.rank ≤ i.val) :
    (A *ᵥ y) i = 0 := by
  change ∑ j, A i j * y j = 0
  apply Finset.sum_eq_zero
  intro j _
  simp [f.apply, Nat.not_lt_of_ge h]

/-- Split the equation obtained by `Transform.solve_iff` into the scalar
equations and zero rows of Lemma 21.24 and Theorem 19.7. -/
theorem mulVec_eq_iff (y : Fin n → R) (b : Fin m → R) :
    A *ᵥ y = b ↔
      (∀ i : Fin f.rank, f.entries i * y (i.castLE f.cols) = b (i.castLE f.rows)) ∧
      ∀ i : Fin m, f.rank ≤ i.val → b i = 0 := by
  constructor
  · intro h
    exact ⟨fun i => (f.mulVec_head y i).symm.trans (congrFun h _),
      fun i hi => (congrFun h i).symm.trans (f.mulVec_zero_row y i hi)⟩
  · rintro ⟨hs, hz⟩
    funext i
    by_cases hi : i.val < f.rank
    · exact (f.mulVec_head y ⟨i.val, hi⟩).trans (hs ⟨i.val, hi⟩)
    · have h := Nat.le_of_not_lt hi
      exact (f.mulVec_zero_row y i h).trans (hz i h).symm

/-- Formula (19.5) and the full solution in diagonal coordinates, including
the integer case of Lemma 21.24. Cancellation in the domain fixes the exact
quotients, leaving every column beyond the rank free. -/
theorem solution_iff [IsDomain R] (y : Fin n → R) (b : Fin m → R) :
    A *ᵥ y = b ↔
      ((∀ i : Fin f.rank, f.entries i ∣ b (i.castLE f.rows)) ∧
        ∀ i : Fin m, f.rank ≤ i.val → b i = 0) ∧
      ∀ i : Fin f.rank, y (i.castLE f.cols) = D.quot (b (i.castLE f.rows)) (f.entries i) := by
  rw [f.mulVec_eq_iff]
  constructor
  · rintro ⟨hs, hz⟩
    have hd : ∀ i : Fin f.rank, f.entries i ∣ b (i.castLE f.rows) :=
      fun i => ⟨y (i.castLE f.cols), (hs i).symm⟩
    refine ⟨⟨hd, hz⟩, fun i => mul_left_cancel₀ (f.entry_ne_zero i) ?_⟩
    rw [hs i, mul_comm, D.exact_mul _ _ (hd i)]
  · rintro ⟨⟨hd, hz⟩, hy⟩
    refine ⟨fun i => ?_, hz⟩
    rw [hy i, mul_comm, D.exact_mul _ _ (hd i)]

/-- In the diagonal coordinates of (19.6) the kernel consists of the free
columns, since each nonzero factor acts injectively over a domain. -/
theorem kernel_iff [IsDomain R] (y : Fin n → R) :
    A *ᵥ y = 0 ↔ ∀ i : Fin f.rank, y (i.castLE f.cols) = 0 := by
  rw [f.mulVec_eq_iff]
  constructor
  · intro h i
    exact (mul_eq_zero_iff_left (f.entry_ne_zero i)).mp (h.1 i)
  · intro h
    refine ⟨fun i => ?_, fun _ _ => rfl⟩
    rw [h i, mul_zero, Pi.zero_apply]

end SHIGURE.Smith.Diagonal
