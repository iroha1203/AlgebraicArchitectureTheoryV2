import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Right
import Mathlib.Data.Fintype.BigOperators

/-!
# 定理21.15 末尾の第一の反例　座標と和

## Implementation notes

三座標の例と減少量の非有界性を同時に扱うため、入力を任意の n 個の座標とする。
一つの座標だけに値を置く入力を用い、未読の座標を変えても観測が同じで、
判定が変わることを証明する。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module
variable (k : Type*) [Field k] (n : ℕ)

/-- 定理21.15 の第一の反例で利用できるのは座標ごとの評価。 -/
def coord (i : Fin n) : Dual k (Fin n → k) := LinearMap.proj i

/-- 定理21.15 の入力の座標和を求める線形汎関数。 -/
def total : Dual k (Fin n → k) := ∑ i, coord k n i

/-- 座標ごとの評価の値。 -/
theorem coord_apply (i : Fin n) (v : Fin n → k) : coord k n i v = v i := rfl

/-- 和の評価の値。 -/
theorem total_apply (v : Fin n → k) : total k n v = ∑ i, v i := by
  simp only [total, LinearMap.sum_apply, coord_apply]

/-- 第 i 座標だけを変更したときに右辺はその値となる。 -/
theorem total_single (i : Fin n) (a : k) : total k n (Pi.single i a) = a := by
  simp [total_apply, Pi.single_apply]

/-- 未読の座標を一つ変えても、選んだ全座標では入力零と同じ値を返す。 -/
theorem unread {s : Finset (Fin n)} {i : Fin n} (h : i ∉ s) (a : k) :
    ∀ j ∈ s, coord k n j (Pi.single i a) = 0 := by
  intro j hj
  rw [coord_apply, Pi.single_eq_of_ne (show j ≠ i from fun e => h (e ▸ hj))]

/-- 反例の零補正での可否は和が零かどうかである。 -/
theorem sum_solvable (v : Fin n → k) :
    (fixed (total k n) 0).Solvable v ↔ ∑ i, v i = 0 := by
  rw [fixed_iff, zero_add, total_apply]

/-- 未読の座標の 0 を 1 に変えた入力では可否が偽になる。 -/
theorem single_impossible (i : Fin n) :
    ¬ (fixed (total k n) 0).Solvable (Pi.single i 1) := by
  rw [fixed_iff, zero_add, total_single]
  exact one_ne_zero

/-- 反例の範囲拡大後の有効な補正は、入力の座標和そのものである。 -/
theorem sum_answer (v : Fin n → k) (h : k) :
    (released (total k n) 0).Valid v (some h) ↔ h = ∑ i, v i := by
  rw [released_iff, zero_add, total_apply]

end SHIGURE.Correction.ScopeExamples
