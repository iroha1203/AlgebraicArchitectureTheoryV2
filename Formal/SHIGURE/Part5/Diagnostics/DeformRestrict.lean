import Formal.SHIGURE.Part5.Diagnostics.DeformCut
import Formal.SHIGURE.Part5.Diagnostics.DeformHomotopy

/-!
# 定理16.22　支持制限上の収縮と双対の同型

## Implementation notes

可視部分系の各式は包含の単射性を用いて全体の式に帰着する。部分系ごとに独立のホモトピーを選ぶと包含との自然性を導けないため、鎖写像と同じ制限をホモトピーにも用いる。
-/

open Finsupp CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}} {Λ : Type w} [CommRing Λ]
variable {T : Type v} {X Y : Type*} {U : Support K T} {W : Support L T}
  {B : X → Set T} {C : Y → Set T}

variable (d : Strong K L Λ) (hd : d.Supported U W) (hu : U.FaceMono) (hw : W.FaceMono)
    (A : Set T)

/-- 定理16.22 の収縮を任意の支持部分集合に制限する。式(16.22a) の全次数を保つ。 -/
def Strong.restrict : Strong (U.visible hu A) (W.visible hw A) Λ where
  r := d.r.restrict hd.r hw hu A
  s := d.s.restrict hd.s hu hw A
  h₀ := cut A W.v W.e d.h₀
  h₁ := cut A W.e W.f d.h₁
  rs₀ x := by
    apply embed_injective A Λ U.v
    rw [Chain.embed_restrict_v,Chain.embed_restrict_v,d.rs₀]
  rs₁ x := by
    apply embed_injective A Λ U.e
    rw [Chain.embed_restrict_e,Chain.embed_restrict_e,d.rs₁]
  rs₂ x := by
    apply embed_injective A Λ U.f
    rw [Chain.embed_restrict_f,Chain.embed_restrict_f,d.rs₂]
  hom₀ x := by
    apply embed_injective A Λ W.v
    erw [map_sub,Chain.embed_restrict_v,Chain.embed_restrict_v,embed_boundary1,
      hd.h₀.embed_cut,d.hom₀]
  hom₁ x := by
    apply embed_injective A Λ W.e
    erw [map_sub,Chain.embed_restrict_e,Chain.embed_restrict_e,map_add,embed_boundary2,
      hd.h₀.embed_cut,hd.h₁.embed_cut,embed_boundary1,d.hom₁]
  hom₂ x := by
    apply embed_injective A Λ W.f
    erw [map_sub,Chain.embed_restrict_f,Chain.embed_restrict_f,hd.h₁.embed_cut,
      embed_boundary2,d.hom₂]

/-- 定理16.22 の支持部分系での全次数の同型。任意の可換係数で成立する。 -/
def Strong.visibleIso (n : ℤ) :
    ((U.visible hu A).cochains Λ).homology n ≅ ((W.visible hw A).cochains Λ).homology n :=
  (d.restrict hd hu hw A).cohomologyIso n

end SHIGURE.Diagnostic.Deformation
