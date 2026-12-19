import Formal.SHIGURE.Part5.Diagnostics.DeformSupport

/-!
# 定理16.22　可視部分セル系への鎖写像の制限

## Implementation notes

定義16.1 の face 単調性により可視部分系は端点と三辺を引き継ぐ。
そこで包含と微分の可換性を基底で示し、定理16.22 の支持条件から得た
`Keeps.embed_cut` を各次数に適用する。制限後の鎖写像条件をセルごとに
計算し直すと各像セルの可視性の証明が重複するため、包含の単射性で全体の式に戻す。
-/

open Finsupp
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type w} [CommRing Λ]
  {T : Type v} {U : Support K T} {W : Support L T}

/-- 定理16.22 の包含の API。定義16.1 の face 単調性が両端の可視性を与える。 -/
theorem embed_boundary1 (hu : U.FaceMono) (A : Set T) (x : (U.visible hu A).E →₀ Λ) :
    embed Λ U.v A ((U.visible hu A).boundary1 Λ x) = K.boundary1 Λ (embed Λ U.e A x) := by
  refine on_basis ((embed Λ U.v A).comp ((U.visible hu A).boundary1 Λ))
    ((K.boundary1 Λ).comp (embed Λ U.e A)) ?_ x
  intro e
  erw [LinearMap.comp_apply, LinearMap.comp_apply, Cells.boundary1_single, map_sub,
    embed_single, embed_single, embed_single, Cells.boundary1_single]
  rfl

/-- 定理16.22 の包含の API。定義16.1 の face 単調性が三辺の各出現の可視性を与える。 -/
theorem embed_boundary2 (hu : U.FaceMono) (A : Set T) (x : (U.visible hu A).F →₀ Λ) :
    embed Λ U.e A ((U.visible hu A).boundary2 Λ x) = K.boundary2 Λ (embed Λ U.f A x) := by
  refine on_basis ((embed Λ U.e A).comp ((U.visible hu A).boundary2 Λ))
    ((K.boundary2 Λ).comp (embed Λ U.f A)) ?_ x
  intro f
  erw [LinearMap.comp_apply, LinearMap.comp_apply, Cells.boundary2_single, map_add, map_sub,
    embed_single, embed_single, embed_single, embed_single, Cells.boundary2_single]
  rfl

namespace Chain

/-- 定理16.22 の鎖写像の制限。定義16.1 の face 単調性と定理16.22 の基底像の
支持包含から、任意の支持部分集合で二つの微分との可換性を得る。 -/
def restrict (a : Chain K L Λ) (ha : a.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
    (A : Set T) : Chain (U.visible hu A) (W.visible hw A) Λ where
  v := cut A U.v W.v a.v
  e := cut A U.e W.e a.e
  f := cut A U.f W.f a.f
  comm₁ x := by
    apply embed_injective A Λ W.v
    erw [embed_boundary1, ha.e.embed_cut, ha.v.embed_cut, embed_boundary1, a.comm₁]
  comm₂ x := by
    apply embed_injective A Λ W.e
    erw [embed_boundary2, ha.f.embed_cut, ha.e.embed_cut, embed_boundary2, a.comm₂]

variable (a : Chain K L Λ) (ha : a.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
  (A : Set T)

/-- 定理16.22 の `restrict` の API。頂点の基底像の支持包含から全体の写像と比較する。 -/
theorem embed_restrict_v (x : (U.visible hu A).V →₀ Λ) :
    embed Λ W.v A ((a.restrict ha hu hw A).v x) = a.v (embed Λ U.v A x) :=
  ha.v.embed_cut A x

/-- 定理16.22 の `restrict` の API。辺の基底像の支持包含から全体の写像と比較する。 -/
theorem embed_restrict_e (x : (U.visible hu A).E →₀ Λ) :
    embed Λ W.e A ((a.restrict ha hu hw A).e x) = a.e (embed Λ U.e A x) :=
  ha.e.embed_cut A x

/-- 定理16.22 の `restrict` の API。面の基底像の支持包含から全体の写像と比較する。 -/
theorem embed_restrict_f (x : (U.visible hu A).F →₀ Λ) :
    embed Λ W.f A ((a.restrict ha hu hw A).f x) = a.f (embed Λ U.f A x) :=
  ha.f.embed_cut A x

end Chain
end SHIGURE.Diagnostic.Deformation
