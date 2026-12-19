import Formal.SHIGURE.Part5.Transport.MateBase
import Formal.SHIGURE.Part5.Transport.MatePaste

/-!
# 定理15.2　混合正方形の生成比較の合成

## Implementation notes

両方向の貼り合わせには命題14.6c の合成比較を使う。逆方向の比較は合成随伴から復元する。
-/

open CategoryTheory CategoryTheory.Functor
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B C E F G : Base k}
  (p : A ⟶ B) (q : A ⟶ C) (s : B ⟶ E) (t : C ⟶ E)

/-- 混合底の正方形に対応する二次元の射。 -/
def mixedCell (h : p ≫ s = q ≫ t) : TwoSquare (push q) (push p) (push t) (push s) :=
  TwoSquare.mk _ _ _ _ (mixedIso p q s t h).hom

/-- 混合底での水平合成。共通の辺 t の随伴を用いる。 -/
theorem mixed_h_paste (q' : C ⟶ F) (s' : E ⟶ G) (t' : F ⟶ G)
    (h : p ≫ s = q ≫ t) (h' : t ≫ s' = q' ≫ t') :
    (𝟙 (pull p) ◫ (Base.comp q q').hom) ≫ mixedMap p (q ≫ q') (s ≫ s') t'
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) =
      ((mateEquiv (adj p) (adj t) (mixedCell p q s t h)).vComp
        (mateEquiv (adj t) (adj t') (mixedCell t q' s' t' h'))).natTrans ≫
          ((Base.comp s s').hom ◫ 𝟙 (pull t')) := by
  refine h_paste (adj p) (adj t) (adj t') (mixedCell p q s t h)
    (mixedCell t q' s' t' h') (Base.comp q q').hom (Base.comp s s').hom
    (τ := (mixedIso p (q ≫ q') (s ≫ s') t'
      (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc])).hom) ?_
  rw [hcomp_id, id_hcomp]
  exact mixedIso_hComp p q s t q' s' t' h h'

/-- 混合底での垂直合成。共通の辺 s を挟む二つの mate を逆順に貼る。 -/
theorem mixed_v_paste (p' : B ⟶ F) (s' : F ⟶ G) (t' : E ⟶ G)
    (h : p ≫ s = q ≫ t) (h' : p' ≫ s' = s ≫ t') :
    ((rightIso ((adj p).comp (adj p')) (adj (p ≫ p')) (Base.comp p p')).hom ◫ 𝟙 (push q)) ≫
        mixedMap (p ≫ p') q s' (t ≫ t')
          (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) =
      ((mateEquiv (adj p') (adj t') (mixedCell p' s s' t' h')).hComp
        (mateEquiv (adj p) (adj t) (mixedCell p q s t h))).natTrans ≫
          (𝟙 (push s') ◫
            (rightIso ((adj t).comp (adj t')) (adj (t ≫ t')) (Base.comp t t')).hom) := by
  refine v_paste (adj p) (adj t) (adj p') (adj t') (mixedCell p q s t h)
    (mixedCell p' s s' t' h') (adj (p ≫ p')) (adj (t ≫ t')) (Base.comp p p') (Base.comp t t')
    (τ := (mixedIso (p ≫ p') q s' (t ≫ t')
      (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc])).hom) ?_
  rw [id_hcomp, hcomp_id]
  exact mixedIso_vComp p q s t p' s' t' h h'

end SHIGURE.Transport.Beck
