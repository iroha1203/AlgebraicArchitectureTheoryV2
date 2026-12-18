import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationWords

/-!
# The inverse limit of integer words in Example 13.8

## Implementation notes

Coordinate `i` first occurs at stage `i + 1`.
Reading it there gives an explicit inverse to truncation and avoids choosing
a representative stage for each coordinate.
-/

noncomputable section
namespace SHIGURE.Determination.Words
open CountableTower

/-- In Example 13.8 each drop preserves all coordinates present at the previous
stage, so a compatible family retains the first value of each coordinate. -/
theorem coordinate_stable (x : Limit (M := stage) drop) {i n : ℕ} (h : i + 1 ≤ n) :
    x.val (i + 1) ⟨i, Nat.lt_succ_self i⟩ = x.val n ⟨i, h⟩ := by
  induction h with
  | refl => rfl
  | @step n h ih =>
    have e := (mem_limit_iff (M := stage) drop _).mp x.property n
    exact ih.trans (congrFun e ⟨i, h⟩)

/-- Example 13.8 identifies the module of all integer sequences with the
inverse limit of the finite words by taking initial segments. -/
def limitEquiv : (ℕ → ℤ) ≃ₗ[ℤ] Limit (M := stage) drop where
  toLinearMap := truncate
  invFun x i := x.val (i + 1) ⟨i, Nat.lt_succ_self i⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext n i
    exact coordinate_stable x (i := i.val) (n := n) i.isLt

/-- The forward comparison in Example 13.8 uses the same truncation map
as the two witnesses to failure of finite determination. -/
theorem limit_equiv_apply (x : ℕ → ℤ) : limitEquiv x = truncate x := rfl

/-- Recover each coordinate in Example 13.8 from its first occurrence. -/
theorem limit_equiv_symm_apply (x : Limit (M := stage) drop) (i : ℕ) :
    limitEquiv.symm x i = x.val (i + 1) ⟨i, Nat.lt_succ_self i⟩ := rfl

/-- In Example 13.8 every compatible family of words extends to a unique sequence. -/
theorem truncate_bijective : Function.Bijective truncate := limitEquiv.bijective

end SHIGURE.Determination.Words
