import Formal.SHIGURE.Part5.Diagnostics.HodgeInput
import Formal.SHIGURE.Part5.Diagnostics.PeriodTriangle

/-!
# 系16.16a　同じ三角形の標準内積座標

## Implementation notes

診断複体の頂点・辺にそれぞれ同じ番号を使い、構成16.2a の微分をそのまま内積空間へ移す。面の空間は有限次元の一般の座標に移しても第二微分は零のままである。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge.Triad
open Triangle
variable (𝕜 : Type*) [RCLike 𝕜]

/-- 系16.16a の三角形で標準内積を持つ三成分。 -/
abbrev Space := EuclideanSpace 𝕜 (Fin 3)

/-- 系16.16a の三角形の 0、1、2 の順の頂点座標。 -/
def vertices : (input.complex 𝕜).X 0 ≃ₗ[𝕜] Space 𝕜 :=
  (vertexEquiv 𝕜).trans (WithLp.linearEquiv 2 𝕜 _).symm

/-- 系16.16a の三角形の 01、12、20 の順の辺座標。 -/
def edges : (input.complex 𝕜).X 1 ≃ₗ[𝕜] Space 𝕜 :=
  (edgeEquiv 𝕜).trans (WithLp.linearEquiv 2 𝕜 _).symm

/-- 系16.16a の頂点座標の評価。 -/
theorem vertices_apply (x : Family.C0 input.visible 𝕜) (i : Fin 3) :
    vertices 𝕜 x i = vertexEquiv 𝕜 x i := rfl

/-- 系16.16a の辺座標の評価。 -/
theorem edges_apply (z : Edges 𝕜) (i : Fin 3) :
    edges 𝕜 z i = edgeEquiv 𝕜 z i := rfl

/-- 系16.16a の三角形の標準内積座標での微分。 -/
abbrev incidence := differential ((input.complex 𝕜).d 0 1) (vertices 𝕜) (edges 𝕜)

/-- 系16.16a の頂点座標での微分は構成16.2a の微分を同じ順の辺座標へ送る。 -/
theorem incidence_vertices (x : Family.C0 input.visible 𝕜) :
    incidence 𝕜 (vertices 𝕜 x) = edges 𝕜 ((input.complex 𝕜).d 0 1 x) :=
  differential_apply ((input.complex 𝕜).d 0 1) (vertices 𝕜) (edges 𝕜) x

/-- 系16.16a の標準内積座標での端点差は循環順で得られる。 -/
theorem incidence_apply (x : Space 𝕜) (i : Fin 3) :
    incidence 𝕜 x i = x (i+1) - x i := by
  obtain ⟨x,rfl⟩ := (vertices 𝕜).surjective x
  rw [incidence_vertices,edges_apply,edgeEquiv_d_apply,vertices_apply,vertices_apply]

/-- 系16.16a の双対サイクル (1,1,1) による周期を標準内積座標で計算する。 -/
theorem period_edges (z : Edges 𝕜) :
    period 𝕜 z = ∑ i, edges 𝕜 z i := by
  rw [Fin.sum_univ_three]
  exact period_eq_sum 𝕜 z

/-- 系16.16a の標準座標で同じ値を三回取るベクトル。 -/
def flat (t : 𝕜) : Space 𝕜 := WithLp.toLp 2 (fun _ => t)

omit [RCLike 𝕜] in
/-- 系16.16a の一定ベクトルの各座標。 -/
theorem flat_apply (t : 𝕜) (i : Fin 3) : flat 𝕜 t i = t := rfl

end SHIGURE.Diagnostic.Hodge.Triad
