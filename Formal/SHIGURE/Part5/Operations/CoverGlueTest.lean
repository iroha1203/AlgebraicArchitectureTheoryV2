import Formal.SHIGURE.Part5.Operations.CoverGlue
import Formal.SHIGURE.Part5.Operations.CoverSheafTest
import Formal.SHIGURE.Part5.Operations.CircuitRepair

/-!
# 構成16.12　三角形の指定類と貼り合わせの検査

## Implementation notes

辺 20 は頂点順に逆らう。頂点順に限定を置かず、同じ被覆の周期 1 と周期 0 を使い、定理12.5 の指定類と補正後の切断を検査する。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Operation
namespace Circuit
open Triangle

variable [LinearOrder cells.V]

/-- 例16.14 の第一の遷移は定理12.5 でも指定類が非零。 -/
theorem specified_pulse : (starLifts cells pulse triangle_simple).specified ≠ 0 :=
  mt (specified_zero_iff_global cells pulse triangle_simple).mp no_pulse_global

/-- 例16.14 の第一の遷移には定理12.5 の整合族がない。 -/
theorem no_matches_pulse (q : (starLifts cells pulse triangle_simple).Choices) :
    ¬ (starLifts cells pulse triangle_simple).Matches q :=
  fun hq => specified_pulse ((starLifts cells pulse triangle_simple).matching_iff.mpr ⟨q,hq⟩)

/-- 例16.14 の第二の遷移では指定類が定理12.5 の側でも消える。 -/
theorem specified_balanced : (starLifts cells balanced triangle_simple).specified = 0 := by
  rw [← signEquiv_obstruction cells noneRelated balanced triangle_simple 0,both_zero.1,map_zero]

/-- 例16.14 の補正 (0,1,2) は構成16.12 の整合する持ち上げを与える。 -/
theorem matches_balanced :
    (starLifts cells balanced triangle_simple).Matches
      ((vertexEquiv cells (Moves noneRelated)).symm fixState) := by
  rw [matches_iff_transition]
  have eq := (diff_eq_mismatch_iff cells noneRelated balanced 0 triangle_simple fixState).mp
    fixState_diff
  rw [zero_add] at eq
  intro e
  exact (transition_forward cells noneRelated balanced triangle_simple e _).symm.trans (eq e)

omit [LinearOrder cells.V] in
/-- 例16.14 の第二の遷移には実際に大域切断が存在する。 -/
theorem balanced_global : Nonempty (States cells balanced ⊤) :=
  (obstruction_zero_iff_global cells noneRelated balanced triangle_simple 0).mp both_zero.1

end Circuit

end SHIGURE.Diagnostic.Operation
