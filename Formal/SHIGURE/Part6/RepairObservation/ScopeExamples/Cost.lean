import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Coordinate
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Free

/-!
# 定理21.15 末尾の第一の反例　判定回数の減少量の非有界性

## Implementation notes

零補正と一変数の補正の次元を実際の補正空間と像の両方で計算する。
補正の次元差を 1 に保ったまま座標数を増やすと、座標評価のみを使う
適応的判定に必要な回数の減少量を任意に大きくできる。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module
noncomputable section
variable (k : Type*) [Field k] (n : ℕ)

/-- 定理21.15 の第一の反例で増える補正像の次元。 -/
def added :=
  finrank k (released (total k n) 0).D.range - finrank k (fixed (total k n) 0).D.range

/-- 補正の零部分空間からスカラー全体への拡大は一次元の追加。 -/
theorem added_one : added k n = 1 := by
  rw [added, released_range, fixed_range, finrank_top, finrank_bot, finrank_self, Nat.sub_zero]

/-- 定理21.15 の第一の反例での補正空間の増分と補正像の増分は等しい。 -/
theorem added_space :
    finrank k k - finrank k (⊥ : Submodule k k) = added k n := by
  rw [finrank_self, finrank_bot, Nat.sub_zero, added_one]

/-- 座標評価だけを候補にしたときの、拡大前後の判定回数の差。 -/
def dropCount :=
  decideCost (coord k n) (fixed (total k n) 0) - decideCost (coord k n) (released (total k n) 0)

/-- 第一の反例での減少量はちょうど座標数。 -/
theorem drop_eq : dropCount k n = (n : ℕ∞) := by
  rw [dropCount, sum_decision_fixed, sum_decision_released, tsub_zero]

/-- 補正を一次元だけ追加した場合の減少量は任意の指定値を超え得る。 -/
theorem unbounded_drop (m : ℕ) :
    ∃ n, added k n = 1 ∧ (m : ℕ∞) < dropCount k n := by
  refine ⟨m + 1, added_one _ _, ?_⟩
  rw [drop_eq]
  exact_mod_cast Nat.lt_succ_self m

/-- 定理21.15 の第一の反例の帰結。次元差だけの関数では一様な有限上界を与えられない。 -/
theorem no_dimension_bound :
    ¬ ∃ f : ℕ → ℕ, ∀ n, dropCount k n ≤ (f (added k n) : ℕ∞) := by
  rintro ⟨f, h⟩
  obtain ⟨i, hi, hlt⟩ := unbounded_drop k (f 1)
  have hle := h i
  rw [hi] at hle
  exact hlt.not_ge hle

end
end SHIGURE.Correction.ScopeExamples
