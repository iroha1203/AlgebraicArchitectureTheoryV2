import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadProjection
import Formal.SHIGURE.Part5.Diagnostics.HodgeTriadNorm

/-!
# 系16.16a　三角形での調和代表と最小残差

## Implementation notes

三角形の標準座標での直交射影を実際の診断複体の指定類に戻す。最小化の範囲は係数体における全ての頂点値で、整数補正での達成は別に確かめる必要がある。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge.Triad
open Triangle
variable (𝕜 : Type*) [RCLike 𝕜]

/-- 系16.16a の面なし三角形の第二微分は内積座標でも零。 -/
theorem faces_zero :
    differential ((input.complex 𝕜).d 1 2) (edges 𝕜) (input.hilbertCoords 𝕜 2) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (edges 𝕜).surjective x
  rw [differential_apply, show (input.complex 𝕜).d 1 2 z = 0 from (closed 𝕜 z).property,
    map_zero,LinearMap.zero_apply]

/-- 系16.16a での任意の三角形の辺値の調和射影は周期の三分の一の一定ベクトル。 -/
theorem projection_edges (z : Edges 𝕜) :
    (projection (input.complex 𝕜) 1 (vertices 𝕜) (edges 𝕜) (input.hilbertCoords 𝕜 2)
      (closed 𝕜 z)).val = flat 𝕜 (period 𝕜 z / 3) := by
  rw [projection_val]
  change (harmonic (incidence 𝕜)
    (differential ((input.complex 𝕜).d 1 2) (edges 𝕜) (input.hilbertCoords 𝕜 2))).starProjection
      (edges 𝕜 z) = _
  rw [faces_zero,starProjection_edges]

/-- 系16.16a での実際の三角形の任意の辺値の最小残差。
標準内積で周期の絶対値を √3 で割った値が達成される。 -/
theorem minimum_edges (z : Edges 𝕜) :
    IsLeast (Set.range (fun c : Family.C0 input.visible 𝕜 =>
      ‖edges 𝕜 (z - (show Edges 𝕜 from (input.complex 𝕜).d 0 1 c))‖)) (‖period 𝕜 z‖ / Real.sqrt 3) := by
  rw [← norm_flat_third 𝕜,← projection_edges]
  exact isLeast_residual (input.complex 𝕜) 1 (vertices 𝕜) (edges 𝕜)
    (input.hilbertCoords 𝕜 2) (closed 𝕜 z)

end SHIGURE.Diagnostic.Hodge.Triad
