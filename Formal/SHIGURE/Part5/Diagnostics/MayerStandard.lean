import Formal.SHIGURE.Part5.Diagnostics.MayerCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# 定理16.24　二座標で構成した錐の射と標準射

## Implementation notes

本文の短完全性では毎次数で細側と粗側の元を別々に持ち上げる。mappingCone.map はコチェインからの降下で定義され、順序を揃えた元の対でそのまま評価できないため、coneMap では §16.2 の prodEquiv によって各座標へ直接写し coneMap_apply を得た。ここで二つの包含上で標準射と同定する。三角圏の追加依存はこの同定に限る。
-/

open CategoryTheory HomologicalComplex CochainComplex
universe r u
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {Λ : Type r} [CommRing Λ] {C D E F : CochainComplex (ModuleCat.{u} Λ) ℤ}
    {a : C ⟶ D} {b : E ⟶ F}

/-- 定理16.24 の任意の比較正方形で、二座標の写像は mathlib の標準の錐の射。 -/
theorem coneMap_eq_mappingCone_map (f : C ⟶ E) (g : D ⟶ F) (h : a ≫ g = f ≫ b) :
    coneMap f g h = mappingCone.map a b f g h := by
  apply HomologicalComplex.hom_ext
  intro n
  have left {X Y : CochainComplex (ModuleCat.{u} Λ) ℤ} (v : X ⟶ Y) (x : X.X (n+1)) :
      Cone.prodEquiv v n ((mappingCone.inl v).v (n+1) n (by lia) x) = (0,x) := by
    rw [Cone.prodEquiv_apply, Cone.coordinates_hom_fst, Cone.coordinates_hom_snd,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      mappingCone.inl_v_snd_v, mappingCone.inl_v_fst_v]
    rfl
  apply mappingCone.ext_from a (n+1) n rfl
  · rw [mappingCone.map, mappingCone.inl_v_desc_f,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Cone.prodEquiv b n).injective
    change Cone.prodEquiv b n ((coneMap f g h).f n
      ((mappingCone.inl a).v (n+1) n (by lia) x)) =
      Cone.prodEquiv b n ((mappingCone.inl b).v (n+1) n (by lia) (f.f (n+1) x))
    rw [coneMap_apply,left,left,map_zero]
  · rw [mappingCone.map, mappingCone.inr_f_desc_f]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (Cone.prodEquiv b n).injective
    change Cone.prodEquiv b n ((coneMap f g h).f n ((mappingCone.inr a).f n x)) =
      Cone.prodEquiv b n ((mappingCone.inr b).f n (g.f n x))
    rw [coneMap_apply,Cone.prodEquiv_inr,Cone.prodEquiv_inr,map_zero]

end SHIGURE.Diagnostic.Gluing
