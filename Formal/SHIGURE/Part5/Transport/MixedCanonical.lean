import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# 命題14.6c　右随伴の一致から得る標準比較

## Implementation notes

右随伴の合成を同じ関手として比較できる場合には、左随伴の一意性を使える。
各射を生成元上で計算するため、単位との等式を成分ごとに取り出す。
-/

open CategoryTheory
universe u v w x
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{x} D]
    {F F' F'' : C ⥤ D} {G G' G'' : D ⥤ C} (a : F ⊣ G) (b : F' ⊣ G')
    (h : G = G')

/-- 右随伴が一致する左随伴同士の標準比較。 -/
def canonical : F ≅ F' := by
  subst G'
  exact a.leftAdjointUniq b

/-- 比較は始点の単位を終点の単位に送る。 -/
theorem canonical_unit (X : C) :
    a.unit.app X ≫ G.map ((canonical a b h).hom.app X) =
      b.unit.app X ≫ eqToHom (Functor.congr_obj h.symm (F'.obj X)) := by
  subst G'
  rw [eqToHom_refl,Category.comp_id]
  exact Adjunction.unit_leftAdjointUniq_hom_app a b X

/-- 単位を保つことが比較を特徴づける。 -/
theorem canonical_ext (e : F ≅ F')
    (he : ∀ X, a.unit.app X ≫ G.map (e.hom.app X) =
      b.unit.app X ≫ eqToHom (Functor.congr_obj h.symm (F'.obj X))) :
    e = canonical a b h := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply (a.homEquiv X _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,he,canonical_unit]

/-- 比較の二段合成は直接の比較になる。 -/
theorem canonical_trans (c : F'' ⊣ G'') (k : G' = G'') :
    canonical a b h ≪≫ canonical b c k = canonical a c (h.trans k) := by
  subst G' G''
  apply canonical_ext
  intro X
  rw [Iso.trans_hom,NatTrans.comp_app,Functor.map_comp,← Category.assoc,
    canonical_unit,eqToHom_refl,Category.comp_id,canonical_unit]

/-- 自分自身への比較は恒等。 -/
theorem canonical_refl : canonical a a rfl = Iso.refl _ := by
  symm
  apply canonical_ext
  intro X
  rw [Iso.refl_hom,NatTrans.id_app,Functor.map_id,eqToHom_refl]
  rfl

/-- 逆向きの標準比較はもとの比較の逆。 -/
theorem canonical_symm : (canonical a b h).symm = canonical b a h.symm := by
  subst G'
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact Adjunction.leftAdjointUniq_inv_app a b X

end SHIGURE.Transport.Multilinear.Mixed
