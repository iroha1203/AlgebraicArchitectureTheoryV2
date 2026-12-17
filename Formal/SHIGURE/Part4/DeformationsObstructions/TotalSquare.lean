import Formal.SHIGURE.Part4.DeformationsObstructions.TotalTerms
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalSign

/-! # The square of the full signed differential -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Grid
variable (B : Grid.{w})

/-- On the leading summand the two middle paths cancel. -/
theorem diff_split (n q : ℕ) (a : B.X n q) :
    B.diff (n+1) q (B.split n q a) = 0 := by
  rw [B.split_eq,map_add,B.diff_top,B.diff_rest,B.diff_top,
    B.split_eq,B.hh,map_zero,zero_add,B.split_eq,B.signed_twice,
    map_zero,map_zero,add_zero,← map_add,← map_add,B.cancel,map_zero,map_zero]

/-- The full square vanishes by removing successive leading components. -/
theorem twice (n q : ℕ) (z : B.diag n q) :
    B.diff (n+1) q (B.diff n q z) = 0 := by
  induction n generalizing q with
  | zero => exact B.diff_split 0 q z
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ := B.decompose n q z
    rw [map_add,B.diff_top,B.diff_rest,map_add,B.diff_split,B.diff_rest,ih,map_zero,zero_add]

/-- No preceding cover component enters the first output. -/
theorem first_diff (n q : ℕ) (z : B.diag n q) :
    B.first (n+1) q (B.diff n q z) = B.h n q (B.first n q z) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨a,b,rfl⟩ := B.decompose n q z
    rw [map_add,B.diff_top,B.diff_rest,map_add,B.first_rest,add_zero,
      map_add,B.first_top,B.first_rest,add_zero]
    rfl

end Grid

end SHIGURE.Totalization
