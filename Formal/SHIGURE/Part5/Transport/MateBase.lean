import Formal.SHIGURE.Part5.Transport.MateMixed

/-!
# 定理15.2　混合底圏での順方向の比較と貼り合わせ

## Implementation notes

命題14.6c の合成比較と設定15.1 の正方形の比較を、いずれも右随伴の一致に
付随する標準同型として計算する。結合子も標準同型なので、左右の貼り合わせでも
上下の貼り合わせでも、両経路は始点と終点の随伴だけから決まる。
-/

open CategoryTheory CategoryTheory.Functor
universe u
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B C E F G : Base k}
  (p : A ⟶ B) (q : A ⟶ C) (s : B ⟶ E) (t : C ⟶ E)

/-- 設定15.1 の比較を二つの合成随伴の標準比較として読む。
右随伴の一致は底圏の可換性と命題14.6c の反変合成則から従う。 -/
theorem mixedIso_eq_canonical (h : p ≫ s = q ≫ t) :
    mixedIso p q s t h = canonical ((adj q).comp (adj t)) ((adj p).comp (adj s))
      ((pull_comp q t).trans ((congrArg pull h.symm).trans (pull_comp p s).symm)) :=
  squareIso_eq q t p s h.symm

/-- §15.1 の横の貼り合わせ。上下の辺をそれぞれ一段の輸送にまとめると、
二つの順方向の比較の水平合成は外周の比較と整合する。 -/
theorem mixedIso_hComp (q' : C ⟶ F) (s' : E ⟶ G) (t' : F ⟶ G)
    (h : p ≫ s = q ≫ t) (h' : t ≫ s' = q' ≫ t') :
    whiskerRight (Base.comp q q').hom (push t') ≫
      (mixedIso p (q ≫ q') (s ≫ s') t'
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc])).hom =
    (TwoSquare.hComp (TwoSquare.mk _ _ _ _ (mixedIso p q s t h).hom)
      (TwoSquare.mk _ _ _ _ (mixedIso t q' s' t' h').hom)).natTrans ≫
      whiskerLeft (push p) (Base.comp s s').hom := by
  suffices isoWhiskerRight (Base.comp q q') (push t') ≪≫
      mixedIso p (q ≫ q') (s ≫ s') t'
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) =
    (associator (push q) (push q') (push t') ≪≫
      isoWhiskerLeft (push q) (mixedIso t q' s' t' h') ≪≫
      (associator (push q) (push t) (push s')).symm ≪≫
      isoWhiskerRight (mixedIso p q s t h) (push s') ≪≫
      associator (push p) (push s) (push s')) ≪≫
        isoWhiskerLeft (push p) (Base.comp s s') from congrArg Iso.hom this
  simp only [mixedIso_eq_canonical, comp_eq_canonical]
  rw [canonical_assoc (adj q) (adj q') (adj t'), canonical_assoc (adj q) (adj t) (adj s'),
    canonical_assoc (adj p) (adj s) (adj s'), canonical_symm, after _ _ _ (adj t'),
    before (adj q), after _ _ _ (adj s'), before (adj p)]
  simp only [canonical_trans]

/-- §15.1 の縦の貼り合わせ。左右の辺を一段の輸送にまとめると、
二つの順方向の比較の垂直合成は外周の比較と整合する。 -/
theorem mixedIso_vComp (p' : B ⟶ F) (s' : F ⟶ G) (t' : E ⟶ G)
    (h : p ≫ s = q ≫ t) (h' : p' ≫ s' = s ≫ t') :
    whiskerLeft (push q) (Base.comp t t').hom ≫
      (mixedIso (p ≫ p') q s' (t ≫ t')
        (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc])).hom =
    (TwoSquare.vComp (TwoSquare.mk _ _ _ _ (mixedIso p q s t h).hom)
      (TwoSquare.mk _ _ _ _ (mixedIso p' s s' t' h').hom)).natTrans ≫
      whiskerRight (Base.comp p p').hom (push s') := by
  suffices isoWhiskerLeft (push q) (Base.comp t t') ≪≫
      mixedIso (p ≫ p') q s' (t ≫ t')
        (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) =
    ((associator (push q) (push t) (push t')).symm ≪≫
      isoWhiskerRight (mixedIso p q s t h) (push t') ≪≫
      associator (push p) (push s) (push t') ≪≫
      isoWhiskerLeft (push p) (mixedIso p' s s' t' h') ≪≫
      (associator (push p) (push p') (push s')).symm) ≪≫
        isoWhiskerRight (Base.comp p p') (push s') from congrArg Iso.hom this
  simp only [mixedIso_eq_canonical, comp_eq_canonical]
  rw [canonical_assoc (adj q) (adj t) (adj t'), canonical_assoc (adj p) (adj s) (adj t'),
    canonical_assoc (adj p) (adj p') (adj s'), canonical_symm, canonical_symm,
    before (adj q), after _ _ _ (adj t'), before (adj p), after _ _ _ (adj s')]
  simp only [canonical_trans]

end SHIGURE.Transport.Beck
