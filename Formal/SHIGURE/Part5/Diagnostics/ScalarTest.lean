import Formal.SHIGURE.Part5.Diagnostics.ScalarRestore
import Formal.SHIGURE.Part5.Operations.CircuitHidden
import Formal.SHIGURE.Part5.Operations.CircuitRepair
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadTest

/-!
# 系16.16a　三角形の実際の補正と五条件

## Implementation notes

例16.14 の状態と遷移から出発する。三角形の最小値を計算する証明と、五条件による実際の補正の可否を結び、非橋辺の可視性を落とした例も同じ係数体で確認する。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
open Triangle Hodge.Triad Operation Operation.Circuit

section
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]

/-- 例16.14 の周期 1 の辺値は係数拡大後も非零類を与える。 -/
theorem expanded_pulse :
    toClass 𝕜 (expandE 𝕜 input (1 ⊗ₜ[ℚ] readEdge input preserves ℚ pulse)) ≠ 0 := by
  rw [expand_readEdge,read_pulse]
  exact first_one_ne_zero 𝕜

/-- 例16.14 の第二の遷移は係数拡大後も同じ整数補正で微分像に入る。 -/
theorem expanded_balanced :
    expandE 𝕜 input (1 ⊗ₜ[ℚ] readEdge input preserves ℚ balanced) =
      (input.complex 𝕜).d 0 1 (readVertex input preserves 𝕜 fixState) := by
  have hfix := fixState_diff
  rw [mismatch_zero] at hfix
  rw [expand_readEdge,← hfix,read_diff]

end

variable (𝕜 : Type r) [RCLike 𝕜]

/-- 系16.16a の三角形の実際の不一致は、標準内積での診断の最小残差を与える。 -/
theorem triangle_magnitude (ξ : cells.E → Moves noneRelated) :
    magnitude 𝕜 input preserves triangle_simple ξ 0 (vertices 𝕜) (edges 𝕜)
      (input.hilbertCoords 𝕜 2) =
    ‖period 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated ξ 0))‖ / Real.sqrt 3 := by
  exact IsLeast.unique
    (magnitude_isLeast 𝕜 input preserves triangle_simple ξ 0 (vertices 𝕜) (edges 𝕜)
      (input.hilbertCoords 𝕜 2))
    (minimum_edges 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated ξ 0)))

/-- 系16.16a の第一の遷移は全ての実際の整数補正について最小値が正の下界になる。 -/
theorem pulse_bound (n : cells.V → Moves noneRelated) :
    1 / Real.sqrt 3 ≤ ‖edges 𝕜 (readEdge input preserves 𝕜
      (mismatch cells noneRelated pulse 0 - diff cells noneRelated n))‖ := by
  have h := (integer_bound 𝕜 input preserves triangle_simple pulse 0
    (vertices 𝕜) (edges 𝕜) (input.hilbertCoords 𝕜 2) n).2
  rwa [triangle_magnitude,period_pulse,norm_one] at h

/-- 系16.16a の五条件を例16.14 の同じ三角形に適用する。
第一の遷移は補正不能で調和成分が残り、第二の遷移は補正 (0,1,2) を持つ。 -/
theorem triangle_repair :
    magnitude 𝕜 input preserves triangle_simple pulse 0 (vertices 𝕜) (edges 𝕜)
      (input.hilbertCoords 𝕜 2) ≠ 0 ∧
    magnitude 𝕜 input preserves triangle_simple balanced 0 (vertices 𝕜) (edges 𝕜)
      (input.hilbertCoords 𝕜 2) = 0 := by
  have he := fun ξ => magnitude_eq_zero_iff_repair 𝕜 input preserves triangle_simple ξ 0
    (vertices 𝕜) (edges 𝕜) (input.hilbertCoords 𝕜 2) complete visible
  exact ⟨mt (he pulse).mp not_correctable, (he balanced).mpr ⟨fixState,fixState_diff⟩⟩

/-- 系16.16a で非橋辺可視性を落とせない。例16.14 の隠れた辺では係数を
拡大しても調和成分は消えるが、同じ整数操作の不一致は補正できない。 -/
theorem hidden_failure :
    magnitude 𝕜 Circuit.hidden preserves triangle_simple pulse 0 (Circuit.hidden.hilbertCoords 𝕜 0)
      (Circuit.hidden.hilbertCoords 𝕜 1) (Circuit.hidden.hilbertCoords 𝕜 2) = 0 ∧
      ¬ ∃ n, diff cells noneRelated n = mismatch cells noneRelated pulse 0 := by
  rw [magnitude_eq_zero_iff,diag_eq_zero_iff_rational]
  exact ⟨hidden_pulse.1,not_correctable⟩

end SHIGURE.Diagnostic.Scalar
