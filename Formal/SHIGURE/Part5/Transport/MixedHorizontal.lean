import Formal.SHIGURE.Part5.Transport.MixedCanonical

/-!
# 命題14.6c　標準比較の水平合成と関手の結合子・単位子

## Implementation notes

解釈と係数変更のどちらの順序にも使えるように、合成可能な随伴について証明する。
比較を生成元ごとに再計算すると三段階の各経路で同じ計算が必要になるため、
`canonical_ext` で合成随伴の単位を保つことに帰着する。
-/

open CategoryTheory
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
namespace SHIGURE.Transport.Multilinear.Mixed

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {T : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} T]
  {F F' : C ⥤ D} {G G' : D ⥤ C} {H H' : D ⥤ E} {K K' : E ⥤ D}
  {L : E ⥤ T} {M : T ⥤ E}

/-- 命題14.6c の各段の右随伴がそれぞれ一致するとき、
`canonical` の水平合成を合成随伴の比較に置き換える補題。 -/
theorem canonical_horizontal (a : F ⊣ G) (a' : F' ⊣ G') (h : G = G')
    (b : H ⊣ K) (b' : H' ⊣ K') (k : K = K') :
    Functor.isoWhiskerRight (canonical a a' h) H ≪≫ Functor.isoWhiskerLeft F' (canonical b b' k) =
      canonical (a.comp b) (a'.comp b') (by rw [h, k]) := by
  subst G' K'
  apply canonical_ext
  intro X
  rw [eqToHom_refl, Category.comp_id, Adjunction.comp_unit_app, Adjunction.comp_unit_app,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map]
  rw [Category.assoc, ← G.map_comp, K.map_comp, b.unit_naturality_assoc,
    canonical_unit, eqToHom_refl, Category.comp_id]
  rw [G.map_comp, ← Category.assoc, canonical_unit, eqToHom_refl, Category.comp_id]

/-- 命題14.6c の三段階の随伴合成では右随伴の括弧を変えても同じ関手になる。
この一致に対する `canonical` を結合子と同定する補題。 -/
theorem canonical_assoc (a : F ⊣ G) (b : H ⊣ K) (c : L ⊣ M) :
    Functor.associator F H L = canonical ((a.comp b).comp c) (a.comp (b.comp c)) rfl := by
  apply canonical_ext
  intro X
  rw [eqToHom_refl]
  simp

/-- 命題14.6c で始域に恒等随伴を挿入したときの `canonical` を左単位子と同定する補題。 -/
theorem canonical_left (a : F ⊣ G) :
    Functor.leftUnitor F = canonical (Adjunction.id.comp a) a rfl := by
  apply canonical_ext
  intro X
  rw [eqToHom_refl]
  simp

/-- 命題14.6c で終域に恒等随伴を挿入したときの `canonical` を右単位子と同定する補題。 -/
theorem canonical_right (a : F ⊣ G) :
    Functor.rightUnitor F = canonical (a.comp Adjunction.id) a rfl := by
  apply canonical_ext
  intro X
  rw [eqToHom_refl]
  simp

end SHIGURE.Transport.Multilinear.Mixed
