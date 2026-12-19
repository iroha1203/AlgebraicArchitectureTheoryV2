import Formal.SHIGURE.Part5.Diagnostics.HodgeTriangle

/-!
# 系16.16a　面なし三角形の調和射影

## Implementation notes

三辺の平均を各辺に置いた候補を、定理16.16 の調和空間への直交射影の一意性で同定する。
射影行列を別に構成せず、構成16.2a の周期と原始元を用いて元の診断複体の微分像を扱う。
面のない例16.14 では第二微分は零であり、その値域には任意の有限次元内積空間を許す。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge.Triad
open Triangle
variable (𝕜 : Type*) [RCLike 𝕜]

/-- 系16.16a の標準内積では、一定ベクトルは端点差の像に直交する。
構成16.2a の端点差の周期が零であることを使う。 -/
theorem flat_mem_orthogonal (t : 𝕜) :
    flat 𝕜 t ∈ (incidence 𝕜).rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := (vertices 𝕜).surjective x
  rw [incidence_vertices, PiLp.inner_apply]
  simp only [flat_apply, ← inner_sum, ← period_edges, period_d, inner_zero_right]

/-- 系16.16a の三辺から平均を引いた差は端点差である。
実・複素係数での除算により周期が零となり、構成16.2a の原始元が使える。 -/
theorem edges_sub_flat_mem_range (z : Edges 𝕜) :
    edges 𝕜 z - flat 𝕜 (period 𝕜 z / 3) ∈ (incidence 𝕜).range := by
  let w : Edges 𝕜 := (edges 𝕜).symm (flat 𝕜 (period 𝕜 z / 3))
  have hw : edges 𝕜 w = flat 𝕜 (period 𝕜 z / 3) := (edges 𝕜).apply_symm_apply _
  have h : period 𝕜 (z - w) = 0 := by
    rw [map_sub, period_edges 𝕜 w, hw]
    simp only [flat_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  refine ⟨vertices 𝕜 (primitive 𝕜 (z - w)), ?_⟩
  rw [incidence_vertices, d_primitive 𝕜 _ h, map_sub, hw]

/-- 系16.16a「同じ三角形の読み取り」の調和射影。実・複素標準内積と面なしの
第二微分を使う。値域の有限次元内積は定理16.16 の仮定である。 -/
theorem starProjection_edges {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [FiniteDimensional 𝕜 Y] (z : Edges 𝕜) :
    (harmonic (incidence 𝕜) (0 : Space 𝕜 →ₗ[𝕜] Y)).starProjection (edges 𝕜 z) =
      flat 𝕜 (period 𝕜 z / 3) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [harmonic_eq_orthogonal, map_zero, LinearMap.range_zero, sup_bot_eq]
    exact flat_mem_orthogonal 𝕜 _
  · rw [harmonic_eq_orthogonal, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_sup_left (edges_sub_flat_mem_range 𝕜 z)

end SHIGURE.Diagnostic.Hodge.Triad
