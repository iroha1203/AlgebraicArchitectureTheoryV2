import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Constant
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Free

/-!
# 定理21.15 末尾の第二の反例　全線形汎関数での増加

## Implementation notes

一次元の入力に対しても、右辺が二成分のときの線形部は単射になり得る。
全線形汎関数を候補にして拡大後の最適回数を式 (21.13) から求める。
これにより数値補正の増加は質問候補を一つに限ったことには依存しない。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision
variable (k : Type*) [Field k]

/-- 第二の反例の線形部は入力の次元と同じ階数 1 を持つ。 -/
theorem second_rank : finrank k (second k).range = 1 :=
  (LinearMap.finrank_range_of_inj (second_injective k)).trans (finrank_self k)

/-- 第二の反例での数値補正の拡大後の最適値。全線形汎関数を許しても一問は必要。 -/
theorem offset_after_free :
    numberCost (dualMenu k k) (released (second k) (offset k)) = 1 := by
  refine (released_numerical _ _ _).trans ((minCount_dual_top (second k)).trans ?_)
  rw [second_rank, Nat.cast_one]

/-- 定理21.15 末尾 (b) の全線形汎関数の場合。判定はともに零、数値は 0 から 1 に増える。 -/
theorem offset_free_counts :
    let q := dualMenu k k
    let B := second k
    let b := offset k
    decideCost q (fixed B b) = 0 ∧ decideCost q (released B b) = 0 ∧
    numberCost q (fixed B b) = 0 ∧ numberCost q (released B b) = 1 :=
  ⟨(before_counts k _).1, released_decision _ _ _, (before_counts k _).2, offset_after_free k⟩

/-- 可解な基準入力がない場合の数値補正の最適値の真の増加。 -/
theorem strict_increase :
    numberCost (dualMenu k k) (fixed (second k) (offset k)) <
      numberCost (dualMenu k k) (released (second k) (offset k)) := by
  rw [(before_counts k _).2, offset_after_free]
  exact zero_lt_one

end SHIGURE.Correction.ScopeExamples
