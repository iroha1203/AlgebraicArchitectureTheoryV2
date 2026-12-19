import Formal.SHIGURE.Part5.Operations.GraphTestReflect

/-!
# 例16.14　一つの実現ラベルでの整数座標

## Implementation notes

整数係数を別に仮定すると、実際の商から読取射への接続が失われる。そこで三角形の唯一の発生ラベルで評価して、原始操作を整数の 1 に対応させる。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

/-- 例16.14 の単一のラベルにおける整数座標。 -/
def integer : Moves noneRelated ≃ₗ[ℤ] ℤ := by
  letI := input.finite_labels
  exact (readEquiv data noneRelated preserves complete).trans {
    toFun := fun f => f Triangle.label
    invFun := fun z _ => z
    left_inv := fun f => funext fun a => congrArg f (label_eq a).symm
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- 例16.14 の整数座標は構成16.12 の読取射の唯一の値。 -/
theorem integer_apply (g : Moves noneRelated) (a : Label data.value) :
    integer g = readout data noneRelated preserves g a := by
  letI := input.finite_labels
  rw [← readEquiv_map data noneRelated preserves complete, label_eq a]
  rfl

/-- 例16.14 の一回の原始操作の整数座標は 1。 -/
theorem integer_step : integer (step noneRelated ((),())) = 1 := by
  rw [integer_apply _ (Operation.label data ((),())),readout_step,if_pos rfl]

/-- 例16.14 の第一の遷移は辺 01 の生成元と残りの零からなる。 -/
theorem pulse_apply (e : Fin 3) : pulse e = if e = 0 then step noneRelated ((),()) else 0 :=
  rfl

/-- 例16.14 の第一の遷移の座標は (1,0,0)。 -/
theorem integer_pulse :
    (fun e : Fin 3 => integer (pulse e)) = ![1,0,0] := by
  funext i
  fin_cases i <;> simp [pulse_apply,integer_step]

/-- 例16.14 の実際の不一致の整数周期を測る。 -/
def total (g : cells.E → Moves noneRelated) : ℤ :=
  integer (g (0 : Fin 3)) + integer (g (1 : Fin 3)) + integer (g (2 : Fin 3))

/-- 例16.14 で三辺の向き 01、12、20 に沿って整数座標を加算する式。 -/
theorem total_apply (g : cells.E → Moves noneRelated) : total g =
    integer (g (0 : Fin 3)) + integer (g (1 : Fin 3)) + integer (g (2 : Fin 3)) := rfl

/-- 例16.14 の第一の遷移の閉路和は 1。 -/
theorem total_pulse : total (mismatch cells noneRelated pulse 0) = 1 := by
  rw [mismatch_zero,total]
  simp [pulse_apply,integer_step]

end Circuit

end SHIGURE.Diagnostic.Operation
