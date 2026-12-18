import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower

/-! # The tower of integer words in Example 13.8

## Implementation notes

The degree-zero tower of Example 13.8 uses the actual finite
products and terminal projections. The shift difference of Appendix
C.4 computes the derived group. Starting with infinite words as the
definition of the limit would leave the truncation comparison open.
-/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CountableTower
namespace Words

/-- Degree zero at stage n consists of words of length n. -/
abbrev stage (n : ℕ) := Fin n → ℤ

/-- Drop only the final coordinate. -/
def drop (n : ℕ) : stage (n+1) →ₗ[ℤ] stage n where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Append zero to lift any word, including the empty one. -/
theorem onto (n : ℕ) : Function.Surjective (drop n) := by
  intro x
  refine ⟨fun i => if h : i.val < n then x ⟨i.val,h⟩ else 0,funext fun i => ?_⟩
  exact dif_pos i.isLt

/-- Vanishing of the actual first derived limit of the word tower. -/
theorem vanishes : Subsingleton (LimOne (M := stage) drop) :=
  (limOne_vanishes_iff _).mpr (shift_surjective _ onto)

/-- Send every sequence to all of its initial words. -/
def truncate : (ℕ → ℤ) →ₗ[ℤ] Limit (M := stage) drop where
  toFun x := ⟨fun _ i => x i.val,(mem_limit_iff _ _).mpr fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A word coordinate of a global sequence. -/
theorem truncate_apply (x : ℕ → ℤ) (n : ℕ) (i : Fin n) :
    (truncate x).val n i = x i.val := rfl

end Words

end SHIGURE.Determination
