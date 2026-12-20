import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Sum
import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Counts
import Formal.SHIGURE.Part6.RepairObservation.Linear.Rank

/-!
# 定理21.15 末尾の第一の反例　全線形汎関数を使える場合

## Implementation notes

既知情報がないときの式 (21.13) により、和が零でないことだけでなく最適値の
下界まで確認する。最適値を達成する具体的な質問は和そのものである。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision
noncomputable section
variable (k : Type*) [Field k]

/-- 定理21.15 の全線形汎関数の候補。 -/
abbrev dualMenu (V : Type*) [AddCommGroup V] [Module k V] (f : Dual k V) : Dual k V := f

variable (n : ℕ)

/-- 第一の反例で、座標数が正なら和は全射。 -/
theorem total_surjective (hn : 0 < n) : Function.Surjective (total k n) :=
  fun a => ⟨Pi.single ⟨0, hn⟩ a, total_single k n _ a⟩

/-- 第一の反例で、座標数が正なら右辺の階数は 1。 -/
theorem total_rank (hn : 0 < n) : finrank k (total k n).range = 1 := by
  rw [LinearMap.range_eq_top.mpr (total_surjective k n hn), finrank_top, finrank_self]

/-- 拡大前は補正像が零なので、判定のための商への射も階数 1 を持つ。 -/
theorem total_direction_rank (hn : 0 < n) :
    finrank k (fixed (total k n) 0).direction.range = 1 := by
  have e : (fixed (total k n) 0).direction.ker = (total k n).ker := by
    ext v
    rw [LinearMap.mem_ker, fixed_direction, LinearMap.mem_ker]
  have h := (fixed (total k n) 0).direction.finrank_range_add_finrank_ker
  rw [e] at h
  exact (Nat.add_right_cancel (h.trans (total k n).finrank_range_add_finrank_ker.symm)).trans
    (total_rank k n hn)

/-- 全線形汎関数が使えるときに和の質問一つが核条件を満たす。 -/
theorem total_question :
    covers (dualMenu k (Fin n → k)) ⊤ (total k n) {total k n} :=
  (covers_iff _ _ _ _).mpr fun _ _ h => h _ (Finset.mem_singleton_self _)

/-- 第一の反例で全線形汎関数を許したときの最小濃度。 -/
theorem total_free (hn : 0 < n) :
    minCount (covers (dualMenu k (Fin n → k)) ⊤ (total k n)) = 1 := by
  refine (minCount_dual_top (total k n)).trans ?_
  rw [total_rank k n hn, Nat.cast_one]

/-- 第一の反例で座標以外も使える場合、判定は 1 回から 0 回、数値補正はともに 1 回。 -/
theorem free_counts (hn : 0 < n) :
    decideCost (dualMenu k (Fin n → k)) (fixed (total k n) 0) = 1 ∧
    decideCost (dualMenu k (Fin n → k)) (released (total k n) 0) = 0 ∧
    numberCost (dualMenu k (Fin n → k)) (fixed (total k n) 0) = 1 ∧
    numberCost (dualMenu k (Fin n → k)) (released (total k n) 0) = 1 :=
  ⟨(fixed_decision _ _).trans (total_free k n hn), released_decision _ _ _,
    (fixed_numerical _ _).trans (total_free k n hn),
    (released_numerical _ _ _).trans (total_free k n hn)⟩

end
end SHIGURE.Correction.ScopeExamples
