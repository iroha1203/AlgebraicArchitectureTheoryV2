import Formal.SHIGURE.Part5.Operations.IntegralComponents
import Formal.SHIGURE.Part5.Diagnostics.ScalarTranspose
import Formal.SHIGURE.Part5.Operations.ReadTest

/-!
# 構成16.28　面なし三角形での整数比較

## Implementation notes

構成16.2a の読み出しを構成16.12 の単位遷移に適用する。診断の周期とラベル付き辺基底の両方で同じ整数値を確認し、零遷移との違いを有理係数にも移す。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit

open Triangle

/-- 構成16.28 の成分基底が一つの例。原始操作を第一辺に置く。 -/
theorem pulse_basis : pulse (0 : Fin 3) = componentBasis noneRelated (Quot.mk noneRelated ((),())) := by
  rw [componentBasis_mk]
  rfl

/-- 構成16.28 で整数上の比較が作る可視座標を第一辺で評価する。 -/
theorem integer_first :
    let _ := input.finite_labels
    let b := Input.visibleBasis ℤ (fun a => (input.visible a).E)
    b.repr ((F input preserves ℤ triangle_simple).f 1 (ULift.up pulse))
      ⟨Triangle.label, edge Triangle.label 0⟩ = 1 := by
  intro _ b
  rw [F_one, read_pulse]
  exact Input.visibleBasis_repr ℤ _ (first ℤ 1) Triangle.label (edge Triangle.label 0)

/-- 構成16.28 の同じ入力で整数診断の周期は単位遷移で 1、零遷移で 0。 -/
theorem integer_period_test :
    period ℤ ((F input preserves ℤ triangle_simple).f 1 (ULift.up pulse)) ≠ 0 ∧
    period ℤ ((F input preserves ℤ triangle_simple).f 1 (ULift.up 0)) = 0 := by
  rw [F_one, read_pulse, period_first, F_one, map_zero, map_zero]
  exact ⟨one_ne_zero, rfl⟩

/-- 構成16.28 の同じ遷移を有理数の比較で読んでも周期は整数値の像になる。 -/
theorem rational_period_test :
    period ℚ ((F input preserves ℚ triangle_simple).f 1 (ULift.up pulse)) =
      (period ℤ ((F input preserves ℤ triangle_simple).f 1 (ULift.up pulse)) : ℚ) := by
  rw [F_one, F_one, read_pulse, read_pulse, period_first, period_first, Int.cast_one]

end Circuit

end SHIGURE.Diagnostic.Operation
