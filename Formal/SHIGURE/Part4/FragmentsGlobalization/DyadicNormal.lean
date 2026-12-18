import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree

/-! # Collecting finitely supported combinations in one stage -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z


variable (R : Type u) [CommRing R]

/-- For the free resolution of Proposition 13.7, moving one term from stage
`i` to a later stage doubles its coefficient at each step. The relation
`b` records the difference over any commutative coefficient ring. -/
private theorem collect_single (i : ℕ) (r : R) (n : ℕ) (h : i ≤ n) :
    ∃ a : R, ∃ y : F R, Finsupp.single i r = a • e R n + b R y := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨r, 0, ?_⟩
    rw [map_zero, add_zero]
    exact (Finsupp.smul_single_one i r).symm
  | succ n _ ih =>
    obtain ⟨a, y, hy⟩ := ih
    refine ⟨a * 2, a • e R n + y, ?_⟩
    rw [hy, map_add, map_smul, relation, mul_smul, smul_sub, ← add_assoc, add_sub_cancel]

/-- In the free resolution of Proposition 13.7, finite support gives a common
stage for all terms modulo the image of `b`, over any commutative ring. -/
theorem collect (x : F R) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ a : R, ∃ y : F R, x = a • e R n + b R y := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, fun _ _ => ⟨0, 0, by simp⟩⟩
  | single i r => exact ⟨i, collect_single R i r⟩
  | add x z hx hz =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hz
    refine ⟨max i j, fun n hn => ?_⟩
    obtain ⟨a, y, hy⟩ := hi n (le_trans (le_max_left i j) hn)
    obtain ⟨c, w, hw⟩ := hj n (le_trans (le_max_right i j) hn)
    refine ⟨a + c, y + w, ?_⟩
    rw [hy, hw, add_smul, map_add, add_add_add_comm]

end SHIGURE.Dyadic
