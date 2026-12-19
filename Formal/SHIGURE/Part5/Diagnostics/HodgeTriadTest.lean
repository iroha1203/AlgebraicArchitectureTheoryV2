import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadMinimum
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadRead

/-!
# 系16.16a　二つの実際の遷移での最小値

## Implementation notes

実・複素係数での下界と整数補正での達成を区別する。第二の遷移は例16.14 の補正自体を用い、診断と整数の補正が同じ頂点値を使うことを確かめる。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge.Triad
open Triangle
variable (𝕜 : Type*) [RCLike 𝕜]

open Operation Operation.Circuit

/-- 系16.16a の第一の遷移 (1,0,0) は、全ての係数体上の補正について
最小残差が 1/√3 である。 -/
theorem minimum_pulse :
    let z := readEdge input preserves 𝕜 (mismatch cells noneRelated pulse 0)
    IsLeast (Set.range (fun c : Family.C0 input.visible 𝕜 =>
      ‖edges 𝕜 (z - (show Edges 𝕜 from (input.complex 𝕜).d 0 1 c))‖)) (1 / Real.sqrt 3) := by
  have h := minimum_edges 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated pulse 0))
  rw [period_pulse,norm_one] at h
  exact h

/-- 系16.16a の第二の遷移 (1,1,−2) の最小残差は零である。 -/
theorem minimum_balanced :
    let z := readEdge input preserves 𝕜 (mismatch cells noneRelated balanced 0)
    IsLeast (Set.range (fun c : Family.C0 input.visible 𝕜 =>
      ‖edges 𝕜 (z - (show Edges 𝕜 from (input.complex 𝕜).d 0 1 c))‖)) 0 := by
  have h := minimum_edges 𝕜 (readEdge input preserves 𝕜 (mismatch cells noneRelated balanced 0))
  rw [period_balanced,norm_zero,zero_div] at h
  exact h

/-- 系16.16a の第二の遷移で実際の整数補正 (0,1,2) の読取りが最小値を実現する。 -/
theorem balanced_attained :
    let z := readEdge input preserves 𝕜 (mismatch cells noneRelated balanced 0)
    let c := readVertex input preserves 𝕜 fixState
    ‖edges 𝕜 (z - (show Edges 𝕜 from (input.complex 𝕜).d 0 1 c))‖ = 0 := by
  dsimp only
  rw [← fixState_diff, read_diff,sub_self,map_zero,norm_zero]

end SHIGURE.Diagnostic.Hodge.Triad
