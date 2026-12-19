import Formal.SHIGURE.Part5.Transport.MateBase

/-!
# 定理15.2　混合底圏の水平恒等正方形

## Implementation notes

混合底圏の恒等射による輸送から恒等関手への比較は命題14.6c の `Base.ident`。
その逆で恒等関手を輸送に取り替え、左右の単位子で表示した恒等正方形と比較する。
-/

open CategoryTheory CategoryTheory.Functor
universe u
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B : Base k}

/-- 命題14.6c の恒等射での比較。底圏の恒等射に沿う制限の恒等則を使い、
恒等随伴を終点とする標準比較として計算する。 -/
theorem ident_eq_canonical (X : Base k) :
    Base.ident X = canonical (adj (𝟙 X)) Adjunction.id (pull_id X) := rfl

/-- §15.1 の水平恒等正方形。上下の恒等関手を恒等射の輸送に取り替えたときの
順方向の比較を、左右の単位子で計算する。 -/
theorem mixedIso_hId (p : A ⟶ B) :
    whiskerRight (Base.ident A).inv (push p) ≫
      (mixedIso p (𝟙 A) (𝟙 B) p (by rw [Category.comp_id, Category.id_comp])).hom =
    (TwoSquare.hId (push p)).natTrans ≫ whiskerLeft (push p) (Base.ident B).inv := by
  have unitors : (TwoSquare.hId (push p)).natTrans =
      (leftUnitor (push p) ≪≫ (rightUnitor (push p)).symm).hom := by
    apply NatTrans.ext
    funext X
    exact (Category.id_comp (𝟙 ((push p).obj X))).symm
  rw [unitors]
  suffices isoWhiskerRight (Base.ident A).symm (push p) ≪≫
      mixedIso p (𝟙 A) (𝟙 B) p (by rw [Category.comp_id, Category.id_comp]) =
    (leftUnitor (push p) ≪≫ (rightUnitor (push p)).symm) ≪≫
      isoWhiskerLeft (push p) (Base.ident B).symm from congrArg Iso.hom this
  rw [ident_eq_canonical, ident_eq_canonical, mixedIso_eq_canonical,
    canonical_left (adj p), canonical_right (adj p)]
  simp only [canonical_symm, after _ _ _ (adj p), before (adj p), canonical_trans]

end SHIGURE.Transport.Beck
