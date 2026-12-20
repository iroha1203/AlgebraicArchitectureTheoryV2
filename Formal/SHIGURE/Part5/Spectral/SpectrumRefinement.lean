import Formal.SHIGURE.Part5.Geometry.EtaleIdempotent

/-!
# 補題D.6　細分した étale 近傍からパラメータ環のスペクトラムへの射

## Implementation notes

補題D.6 の冪等元の方程式を近傍へ降ろす際、`exists_refinement` で得た準同型を
`toSpecΓ` と `Spec.map` でスキームの射に移す。近傍をアフィンに取り直すと指定点や
切断の制限を移す作業が要るため、任意の近傍のまま元の準同型を回収する。
-/

open CategoryTheory AlgebraicGeometry CommRingCat

universe u

namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω]
  (x : Spec (.of Ω) ⟶ B) {V : B.Etale} (y : (lifts x).obj V)

/-- 補題D.6 の指定剰余解を通る étale 近傍を扱う `exists_refinement` の補助補題。
本文の幾何点とその近傍に対し、解のパラメータ環 `D` と指定値 `f` を取る。
射の構成には幾何点の体の分離閉性は要らない。
基底自身を最初の近傍とした細分が `k` と制限式 `hk`・評価式 `hf` を与える。 -/
theorem parameter_chart (D : Type u) [CommRing D] [Algebra Γ(B, ⊤) D]
    (f : D →+* Ω) (k : D →+* functions V)
    (hk : k.comp (algebraMap Γ(B, ⊤) D) = (overBase V).hom.appTop.hom)
    (hf : (evaluate x y).comp k = f) :
    ∃ r : (overBase V).left ⟶ Spec (.of D),
      r ≫ Spec.map (ofHom (algebraMap Γ(B, ⊤) D)) = (overBase V).hom ≫ B.toSpecΓ ∧
      arrow x y ≫ r = Spec.map (ofHom f) ∧
      ((Scheme.ΓSpecIso (.of D)).inv ≫ r.appTop).hom = k := by
  refine ⟨(overBase V).left.toSpecΓ ≫ Spec.map (ofHom k), ?_, ?_, ?_⟩
  · have h : ofHom (algebraMap Γ(B, ⊤) D) ≫ ofHom k = (overBase V).hom.appTop :=
      CommRingCat.hom_ext hk
    rw [Category.assoc, ← Spec.map_comp, h]
    exact (Scheme.toSpecΓ_naturality (overBase V).hom).symm
  · have h : ofHom k ≫ (arrow x y).appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = ofHom f :=
      CommRingCat.hom_ext hf
    rw [← h, Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom,
      ← Category.assoc, Scheme.toSpecΓ_naturality]
  · rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
    rfl

end SHIGURE.SmallEtale
