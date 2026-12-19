import Formal.SHIGURE.Part5.Diagnostics.HodgeTriangle
import Formal.SHIGURE.Part5.Operations.CircuitRepair

/-!
# 系16.16a　実際の整数周期と両遷移

## Implementation notes

例16.14 の商群の元を読み、同じ微分と双対サイクルに適用する。辺値を標準座標で別に仮定すると、整数補正と同じ入力を扱うことが保証できない。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge.Triad
open Triangle
variable (𝕜 : Type*) [RCLike 𝕜]

open Operation Operation.Circuit

/-- 系16.16a の実際の三角形の辺値の各整数座標を係数体へ送る。 -/
theorem edges_read (g : cells.E → Moves noneRelated) (i : Fin 3) :
    edges 𝕜 (readEdge input preserves 𝕜 g) i = (integer (g i) : 𝕜) := by
  rw [edges_apply, edgeEquiv_apply, readEdge_apply, integer_apply _ Triangle.label]
  rfl

/-- 系16.16a の双対サイクル (1,1,1) が実際の整数周期を読む。 -/
theorem triangle_pair_read (g : cells.E → Moves noneRelated) :
    Period.pairing (input.complex 𝕜) 1 (toClass 𝕜 (readEdge input preserves 𝕜 g))
      (chainClass _ 1 (Period.triangleCycle 𝕜)) = (total g : 𝕜) := by
  rw [Period.triangle_pair,period_edges,Fin.sum_univ_three,edges_read,edges_read,edges_read,
    total_apply,Int.cast_add,Int.cast_add]

/-- 系16.16a の第一の遷移の実際の不一致の診断座標。 -/
theorem read_first :
    (fun i => edges 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated pulse 0)) i) =
      ![1,0,0] := by
  rw [mismatch_zero]
  funext i
  rw [edges_read,congrFun integer_pulse i]
  fin_cases i <;> simp

/-- 系16.16a の第二の遷移の実際の不一致の診断座標。 -/
theorem read_second :
    (fun i => edges 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated balanced 0)) i) =
      ![1,1,-2] := by
  rw [mismatch_zero]
  funext i
  rw [edges_read,integer_balanced]
  fin_cases i <;> simp

/-- 系16.16a の第一の遷移の周期は 1。 -/
theorem period_pulse :
    period 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated pulse 0)) = 1 := by
  rw [← Period.triangle_pair,triangle_pair_read,total_pulse,Int.cast_one]

/-- 系16.16a の第二の遷移の周期は零。 -/
theorem period_balanced :
    period 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated balanced 0)) = 0 := by
  rw [← Period.triangle_pair,triangle_pair_read,total_balanced,Int.cast_zero]

end SHIGURE.Diagnostic.Hodge.Triad
