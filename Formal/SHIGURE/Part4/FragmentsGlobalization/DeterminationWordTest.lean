import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationWords

/-! # No finite observation suffices in Example 13.8 -/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CountableTower
namespace Words

/-- Counterexample in Example 13.8. Insert a single one at index N,
the first coordinate absent from a word of length N. It is visible
at every larger stage, including when the initial word is empty. -/
theorem witnesses (N : ℕ) :
    ∃ x y : Limit (M := stage) drop,
      (∀ n ≤ N, x.val n = y.val n) ∧ ∀ n > N, x.val n ≠ y.val n := by
  refine ⟨truncate 0,truncate (fun i => if i = N then 1 else 0),?_,?_⟩
  · intro n hn
    funext i
    rw [truncate_apply,truncate_apply,if_neg (ne_of_lt (i.isLt.trans_le hn))]
    rfl
  · intro n hn e
    have h := congrFun e ⟨N,hn⟩
    rw [truncate_apply,truncate_apply] at h
    simp at h

/-- Thus no stage evaluation is injective despite derived vanishing. -/
theorem not_injective (N : ℕ) :
    ¬ Function.Injective (fun x : Limit (M := stage) drop => x.val N) := by
  obtain ⟨x,y,h,k⟩ := witnesses N
  intro e
  exact k (N+1) (Nat.lt_succ_self N) (congrArg (fun z => z.val (N+1)) (e (h N le_rfl)))

end Words

end SHIGURE.Determination
