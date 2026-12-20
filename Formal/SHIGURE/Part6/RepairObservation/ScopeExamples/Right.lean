import Formal.SHIGURE.Part6.RepairObservation.Linear.Counts
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# 定理21.15 末尾の二例で共通な補正範囲

## Implementation notes

補正を許さない側は零部分空間からの包含、全ての補正を許す側は恒等写像を取る。
両者の入力と右辺は同じに保つ。既知情報なしの入力を全体集合として表し、
問い合わせ回数には同じ適応的手続きの最適値を使う。
-/

namespace SHIGURE.Correction.ScopeExamples

open Module Query.Decision
noncomputable section
variable {k V H Y : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  (B : V →ₗ[k] Y) (b : Y)

/-- 定理21.15 の反例で補正を許さない方程式。 -/
def fixed : Correction k V ↥(⊥ : Submodule k Y) Y :=
  ⟨(⊥ : Submodule k Y).subtype, B, b⟩

/-- 定理21.15 の反例で全空間の補正を許す方程式。 -/
def released : Correction k V Y Y := ⟨LinearMap.id, B, b⟩

/-- 元の許可範囲での補正像は零部分空間。 -/
theorem fixed_range : (fixed B b).D.range = ⊥ := Submodule.range_subtype _

/-- 拡大した許可範囲での補正像は全空間。 -/
theorem released_range : (released B b).D.range = ⊤ := LinearMap.range_id

/-- 定理21.15 の範囲拡大の仮定。入力作用素と定数項は共通で、補正像が拡大する。 -/
theorem expands :
    (fixed B b).B = (released B b).B ∧ (fixed B b).b = (released B b).b ∧
      (fixed B b).D.range ≤ (released B b).D.range :=
  ⟨rfl, rfl, (fixed_range B b).le.trans bot_le⟩

/-- 補正を許さないときは右辺が零の場合だけ可解。 -/
theorem fixed_iff (v : V) : (fixed B b).Solvable v ↔ b + B v = 0 := by
  rw [solvable_iff_mem, fixed_range]
  exact Submodule.mem_bot k

/-- 補正を許さないときに方向が障害類に写って消える条件。 -/
theorem fixed_direction (v : V) : (fixed B b).direction v = 0 ↔ B v = 0 := by
  rw [direction_eq_zero, fixed_range]
  exact Submodule.mem_bot k

/-- 拡大後は全ての入力で右辺そのものが有効な補正。 -/
theorem released_valid (v : V) : (released B b).Valid v (some (b + B v)) := rfl

/-- 拡大後の補正は一意で右辺に等しい。 -/
theorem released_iff (v : V) (h : Y) :
    (released B b).Valid v (some h) ↔ h = b + B v := Iff.rfl

/-- 拡大後の可否は常に真。 -/
theorem released_solvable (v : V) : (released B b).Solvable v := ⟨_, released_valid B b v⟩

variable {J : Type*} (q : J → Dual k V) (E : Correction k V H Y)

/-- 定理21.15 の両例で使う、既知情報なしの適応的判定問い合わせ数。 -/
abbrev decideCost := adaptiveCount (ask Set.univ q) (fun v => E.Decision v.val)

/-- 定理21.15 の両例で使う、既知情報なしの適応的数値補正問い合わせ数。 -/
abbrev numberCost := adaptiveCount (ask Set.univ q) (fun v => E.Valid v.val)

end
end SHIGURE.Correction.ScopeExamples
