import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialCut

/-!
# Cuts of faces and degeneracies in the polynomial resolution (Appendix C.1)

The outermost polynomial variable corresponds to vertex zero. The cuts below
the outermost stage determine the action on its index. After reversal, a map
fixing vertex zero sends the last vertex to the last vertex, so that it suffices
to compare the remaining vertices.
-/

namespace SHIGURE.PolynomialResolution

/-- For a map fixing zero, a cut below the outermost stage is determined
by the images of the successor vertices. -/
private theorem cut_eq_of_map_zero {m n : ℕ} (f : Fin (m+1) →o Fin (n+1))
    (hf : f 0 = 0) {j a : ℕ} (hj : j ≤ n) (ha : a ≤ m)
    (h : ∀ x : Fin m, (f x.rev.succ).rev.val < j ↔ x.val < a) :
    cut f j = a := by
  have hle : cut f j ≤ m := by
    apply le_of_not_gt
    intro hgt
    have hlast := (cut_lt f j (Fin.last m)).mp hgt
    rw [Fin.rev_last, hf, Fin.rev_zero, Fin.val_last] at hlast
    exact (not_lt_of_ge hj) hlast
  apply cut_ext hle ha
  intro x
  refine (cut_lt f j x.castSucc).trans ?_
  rw [Fin.rev_castSucc]
  exact h x

/-- The zeroth face evaluates the outermost polynomial, leaving all inner
stages unchanged. -/
theorem cut_delta_zero (n j : ℕ) (hj : j ≤ n+1) :
    cut (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom j = j := by
  apply cut_ext (cut_le _ _) hj
  intro x
  rw [cut_lt]
  change x.rev.succ.rev.val < j ↔ x.val < j
  rw [Fin.rev_succ, Fin.rev_rev, Fin.val_castSucc]

/-- The other face in degree one uses the augmentation on the variable index. -/
theorem cut_delta_one (j : ℕ) (hj : j ≤ 1) :
    cut (SimplexCategory.δ (1 : Fin 2)).toOrderHom j = 0 := by
  refine cut_eq_of_map_zero (m := 0) (n := 1) _ ?_ hj le_rfl ?_
  · exact Fin.one_succAbove_zero (n := 0)
  · exact fun x => Fin.elim0 x

/-- A positive face acts inside the outermost variable by the preceding face. -/
theorem cut_delta_succ (n : ℕ) (i : Fin (n+2)) (j : ℕ) (hj : j ≤ n+2) :
    cut (SimplexCategory.δ i.succ).toOrderHom j =
      cut (SimplexCategory.δ i).toOrderHom j := by
  refine cut_eq_of_map_zero (m := n+1) (n := n+2) _ ?_ hj (cut_le _ _) ?_
  · exact Fin.succ_succAbove_zero i
  · intro x
    rw [cut_lt]
    change (i.succ.succAbove x.rev.succ).rev.val < j ↔ (i.succAbove x.rev).rev.val < j
    rw [Fin.succ_succAbove_succ, Fin.rev_succ, Fin.val_castSucc]

/-- A positive degeneracy acts on the index by the preceding degeneracy. -/
theorem cut_sigma_succ (n : ℕ) (i : Fin (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    cut (SimplexCategory.σ i.succ).toOrderHom j =
      cut (SimplexCategory.σ i).toOrderHom j := by
  refine cut_eq_of_map_zero (m := n+2) (n := n+1) _ ?_ hj (cut_le _ _) ?_
  · exact Fin.predAbove_right_zero (i := i.succ)
  · intro x
    rw [cut_lt]
    change (i.succ.predAbove x.rev.succ).rev.val < j ↔ (i.predAbove x.rev).rev.val < j
    rw [Fin.succ_predAbove_succ, Fin.rev_succ, Fin.val_castSucc]

/-- The zeroth degeneracy repeats the outermost variable and preserves
the stages indexing it. -/
theorem cut_sigma_zero (n j : ℕ) (hj : j ≤ n) :
    cut (SimplexCategory.σ (0 : Fin (n+1))).toOrderHom j = j := by
  refine cut_eq_of_map_zero (m := n+1) (n := n) _ ?_ hj (Nat.le.step hj) ?_
  · exact Fin.predAbove_right_zero (i := (0 : Fin (n+1)))
  · intro x
    change ((0 : Fin (n+1)).predAbove x.rev.succ).rev.val < j ↔ x.val < j
    rw [Fin.predAbove_zero_succ, Fin.rev_rev]

end SHIGURE.PolynomialResolution
