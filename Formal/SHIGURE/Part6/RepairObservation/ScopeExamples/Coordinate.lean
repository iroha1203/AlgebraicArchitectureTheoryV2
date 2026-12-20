import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Sum
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Counts

/-!
# 定理21.15 末尾の第一の反例　固定した座標評価での最適値

## Implementation notes

座標評価しかない場合、和の核条件を満たす集合は全座標の集合に限る。
この静的な計算を定理21.6 で適応的最適値に戻すので、途中で次の質問を
変える手続きも含めて下界を得られる。
-/

namespace SHIGURE.Correction.ScopeExamples

open Query Query.Decision
variable (k : Type*) [Field k] (n : ℕ)

/-- 零入力と未読の一座標だけを変えた入力では、同じ返答で可否が異なる。 -/
theorem unread_pair {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    observe (ask Set.univ (coord k n)) s ⟨0, Set.mem_univ _⟩ =
      observe (ask Set.univ (coord k n)) s ⟨Pi.single i 1, Set.mem_univ _⟩ ∧
    (fixed (total k n) 0).Solvable 0 ∧
      ¬ (fixed (total k n) 0).Solvable (Pi.single i 1) := by
  refine ⟨?_, origin_fixed _, single_impossible k n i⟩
  funext j
  exact (map_zero (coord k n j.val)).trans (unread k n hi 1 j.val j.property).symm

/-- 第一の反例の核条件は全座標を含むことと同値。 -/
theorem coordinate_iff (s : Finset (Fin n)) :
    covers (coord k n) ⊤ (total k n) s ↔ s = Finset.univ := by
  rw [covers_iff]
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have he := h (Pi.single i 1) Submodule.mem_top (unread k n hi 1)
    rw [total_single] at he
    exact one_ne_zero he
  · rintro rfl v _ hv
    have h : v = 0 := funext fun i => hv i (Finset.mem_univ _)
    rw [h, map_zero]

/-- 座標和の核条件を満たす質問集合の最小濃度は座標数そのもの。 -/
theorem coordinate_min :
    minCount (covers (coord k n) ⊤ (total k n)) = (n : ℕ∞) := by
  apply le_antisymm
  · have h := minCount_le ((coordinate_iff k n Finset.univ).mpr rfl)
    simpa using h
  · apply le_minCount
    intro s hs
    rw [(coordinate_iff k n s).mp hs, Finset.card_univ, Fintype.card_fin]

/-- 定理21.15 の第一の反例。拡大前の判定は適応的に質問しても n 回必要。 -/
theorem sum_decision_fixed :
    decideCost (coord k n) (fixed (total k n) 0) = (n : ℕ∞) :=
  (fixed_decision _ _).trans (coordinate_min k n)

/-- 反例の拡大後の判定の最適値は零。 -/
theorem sum_decision_released :
    decideCost (coord k n) (released (total k n) 0) = 0 :=
  released_decision _ _ _

/-- 反例の拡大前の数値補正には n 回必要。 -/
theorem sum_numerical_fixed :
    numberCost (coord k n) (fixed (total k n) 0) = (n : ℕ∞) :=
  (fixed_numerical _ _).trans (coordinate_min k n)

/-- 反例の拡大後の数値補正にも n 回必要。 -/
theorem sum_numerical_released :
    numberCost (coord k n) (released (total k n) 0) = (n : ℕ∞) :=
  (released_numerical _ _ _).trans (coordinate_min k n)

end SHIGURE.Correction.ScopeExamples
