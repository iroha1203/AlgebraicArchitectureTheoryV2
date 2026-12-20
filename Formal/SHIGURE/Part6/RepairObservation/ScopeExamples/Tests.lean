import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Cost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-!
# 定理21.15 末尾の第一の反例　𝔽₂ の三座標

## Implementation notes

一般の座標和の結果を三座標の二元体に適用する。同じ右辺に対して
問い合わせ候補だけを全線形汎関数に替えた場合の最適回数も合わせて述べる。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision

/-- 定理21.15 の三変数の例での右辺。 -/
theorem three_sum (v : Fin 3 → ZMod 2) :
    total (ZMod 2) 3 v = v 0 + v 1 + v 2 :=
  (total_apply _ _ v).trans (Fin.sum_univ_three v)

/-- 𝔽₂ の三座標の例で零補正の可否は三成分の和の零性。 -/
theorem three_test (v : Fin 3 → ZMod 2) :
    (fixed (total (ZMod 2) 3) 0).Solvable v ↔ v 0 + v 1 + v 2 = 0 := by
  rw [fixed_iff, zero_add, three_sum]

/-- 𝔽₂ の三座標の例で拡大後の補正は三成分の和。 -/
theorem three_output (v : Fin 3 → ZMod 2) :
    (released (total (ZMod 2) 3) 0).Valid v (some (v 0 + v 1 + v 2)) := by
  rw [released_iff, zero_add, three_sum]

/-- 定理21.15 末尾 (a)。座標評価だけの適応的最適値は判定が 3 から 0、数値はともに 3。 -/
theorem three_counts :
    let q := coord (ZMod 2) 3
    let B := total (ZMod 2) 3
    decideCost q (fixed B 0) = 3 ∧ decideCost q (released B 0) = 0 ∧
    numberCost q (fixed B 0) = 3 ∧ numberCost q (released B 0) = 3 := by
  dsimp only
  rw [sum_decision_fixed, sum_decision_released, sum_numerical_fixed, sum_numerical_released]
  simp

/-- 定理21.15 末尾 (a)。減少量 3 が実際の次元差 1 を上回る。 -/
theorem three_drop : added (ZMod 2) 3 = 1 ∧ dropCount (ZMod 2) 3 = 3 ∧
    (added (ZMod 2) 3 : ℕ∞) < dropCount (ZMod 2) 3 := by
  rw [added_one, drop_eq]
  refine ⟨rfl, by simp, ?_⟩
  exact_mod_cast (by decide : (1 : ℕ) < 3)

/-- 定理21.15 末尾 (a)。全線形汎関数を使える場合は和を一度読むだけで足りる。 -/
theorem three_free :
    let q := dualMenu (ZMod 2) (Fin 3 → ZMod 2)
    let B := total (ZMod 2) 3
    decideCost q (fixed B 0) = 1 ∧ decideCost q (released B 0) = 0 ∧
    numberCost q (fixed B 0) = 1 ∧ numberCost q (released B 0) = 1 :=
  free_counts (ZMod 2) 3 (by decide)

/-- 固定候補では、三座標を使う必要があるが、右辺の階数は 1 にすぎない。 -/
theorem three_rank :
    finrank (ZMod 2) (fixed (total (ZMod 2) 3) 0).direction.range = 1 ∧
    finrank (ZMod 2) (total (ZMod 2) 3).range = 1 ∧
      minCount (covers (coord (ZMod 2) 3) ⊤ (total (ZMod 2) 3)) = 3 := by
  refine ⟨total_direction_rank _ _ (by decide), total_rank _ _ (by decide), ?_⟩
  rw [coordinate_min]
  simp

end SHIGURE.Correction.ScopeExamples
