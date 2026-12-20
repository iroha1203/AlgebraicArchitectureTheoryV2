import Formal.SHIGURE.Part6.RepairObservation.ScopeExamples.Right

/-!
# 定理21.15 末尾の方程式に対する適応的最適値

## Implementation notes

既知情報なしでは方向の部分空間は全空間となる。定理21.6 を実際の方程式に
適用し、可解な基準点がある場合に限って、最悪回数を有限集合の最小濃度へ移す。
定数項のある場合も拡大後は可解なので、数値補正の計算に同じ式を使える。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision
variable {k V Y : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Y] [Module k Y] {J : Type*} (q : J → Dual k V)
  (B : V →ₗ[k] Y) (b : Y)

/-- 既知情報なしでは入力全体が、任意の入力を基準点とする全空間の平行移動。 -/
theorem all_inputs (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (x : (Set.univ : Set V)) (v : V) : v ∈ (Set.univ : Set V) ↔ v - x.val ∈ (⊤ : Submodule k V) :=
  iff_of_true (Set.mem_univ _) Submodule.mem_top

/-- 定数項が零なら元の許可範囲でも入力零は可解。 -/
theorem origin_fixed : (fixed B 0).Solvable 0 :=
  (fixed_iff B 0 0).mpr (by rw [map_zero, add_zero])

/-- 定理21.15 の零補正の方程式では、判定のために隠せる方向は B の核に属する。 -/
theorem fixed_test :
    covers q ⊤ (fixed B b).direction = covers q ⊤ B := by
  funext s
  apply propext
  rw [covers_iff, covers_iff]
  simp only [fixed_direction]

/-- 定理21.15 の第一の反例で元の判定の最適値を B に帰着する。 -/
theorem fixed_decision : decideCost q (fixed B 0) = minCount (covers q ⊤ B) := by
  exact ((fixed B 0).decision_count q (all_inputs k V)
    (x := ⟨0, Set.mem_univ _⟩) (origin_fixed B)).trans (congrArg minCount (fixed_test q B 0))

/-- 元の許可範囲での数値補正の最適値。零入力が可解なので定理21.6 が使える。 -/
theorem fixed_numerical : numberCost q (fixed B 0) = minCount (covers q ⊤ B) :=
  (fixed B 0).numerical_count q (all_inputs k V) (x := ⟨0, Set.mem_univ _⟩) (origin_fixed B)

/-- 拡大後の判定は全入力で可解と答えればよい。 -/
theorem released_decision : decideCost q (released B b) = 0 :=
  adaptiveCount_zero _ true fun v =>
    ((released B b).decide_true _).mpr (released_solvable B b v.val)

/-- 定数項によらず拡大後の数値補正には B の値が必要十分。 -/
theorem released_numerical : numberCost q (released B b) = minCount (covers q ⊤ B) :=
  (released B b).numerical_count q (all_inputs k V)
    (x := ⟨0, Set.mem_univ _⟩) (released_solvable B b 0)

end SHIGURE.Correction.ScopeExamples
