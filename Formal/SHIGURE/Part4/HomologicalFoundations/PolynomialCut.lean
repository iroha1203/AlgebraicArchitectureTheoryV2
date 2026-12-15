import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Inverse images of layers in the polynomial resolution (Appendix C.1)

Implementation notes. Vertices index the free algebra layers from outside to inside. The innermost
`i` layers thus correspond to the last `i` vertices. Their inverse image is
again a final segment, including when the source is empty (augmentation).
-/

namespace SHIGURE.PolynomialResolution

variable {m n p : ℕ}

/-- The number of source layers over the innermost `i` target layers.
Counting from the inside, each retained index contributes its successor
to the supremum, which is zero for an empty inverse image. -/
def cut (f : Fin m →o Fin n) : ℕ →o ℕ where
  toFun i := (Finset.univ.filter fun j : Fin m => (f j.rev).rev.val < i).sup
    fun j => j.val + 1
  monotone' := by
    intro i k hik
    apply Finset.sup_mono
    intro j hj
    obtain ⟨hu, h⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hu, lt_of_lt_of_le h hik⟩

/-- The selected layers are exactly those whose images are selected. -/
theorem cut_lt (f : Fin m →o Fin n) (i : ℕ) (j : Fin m) :
    j.val < cut f i ↔ (f j.rev).rev.val < i := by
  simp only [cut, OrderHom.coe_mk, Finset.lt_sup_iff, Finset.mem_filter,
    Finset.mem_univ, true_and, Nat.lt_succ_iff]
  constructor
  · rintro ⟨l, hl, hjl⟩
    have h : (f j.rev).rev ≤ (f l.rev).rev :=
      Fin.rev_le_rev.mpr (f.monotone (Fin.rev_le_rev.mpr hjl))
    exact Nat.lt_of_le_of_lt h hl
  · exact fun h => ⟨j, h, le_rfl⟩

/-- The inverse image fits in the source. -/
theorem cut_le (f : Fin m →o Fin n) (i : ℕ) : cut f i ≤ m := by
  simp only [cut, OrderHom.coe_mk]
  exact Finset.sup_le fun j _ => j.isLt

/-- A length bounded by `m` is determined by the indices it includes. -/
theorem cut_ext {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : ∀ j : Fin m, j.val < a ↔ j.val < b) : a = b := by
  apply le_antisymm
  · apply le_of_not_gt
    intro hba
    exact (lt_irrefl b) ((h ⟨b, lt_of_lt_of_le hba ha⟩).mp hba)
  · apply le_of_not_gt
    intro hab
    exact (lt_irrefl a) ((h ⟨a, lt_of_lt_of_le hab hb⟩).mpr hab)

/-- The empty segment has empty inverse image. -/
theorem cut_zero (f : Fin m →o Fin n) : cut f 0 = 0 := by
  apply cut_ext (cut_le f 0) (Nat.zero_le m)
  intro j
  rw [cut_lt]
  exact iff_of_false (Nat.not_lt_zero _) (Nat.not_lt_zero _)

/-- All source vertices lie over the full target. -/
theorem cut_top (f : Fin m →o Fin n) : cut f n = m := by
  apply cut_ext (cut_le f n) le_rfl
  intro j
  rw [cut_lt]
  exact iff_of_true (f j.rev).rev.isLt j.isLt

/-- The identity preserves every segment within the vertex set. -/
theorem cut_id (i : ℕ) (hi : i ≤ n) : cut (OrderHom.id : Fin n →o Fin n) i = i := by
  apply cut_ext (cut_le _ _) hi
  intro j
  rw [cut_lt]
  change j.rev.rev.val < i ↔ j.val < i
  rw [Fin.rev_rev]

/-- Inverse images compose contravariantly at every layer. -/
theorem cut_comp (f : Fin m →o Fin n) (g : Fin n →o Fin p) :
    cut (g.comp f) = (cut f).comp (cut g) := by
  apply OrderHom.ext
  funext i
  change cut (g.comp f) i = cut f (cut g i)
  apply cut_ext (cut_le _ _) (cut_le _ _)
  intro j
  rw [cut_lt, cut_lt, cut_lt]
  change (g (f j.rev)).rev.val < i ↔ (g (f j.rev).rev.rev).rev.val < i
  rw [Fin.rev_rev]

end SHIGURE.PolynomialResolution
