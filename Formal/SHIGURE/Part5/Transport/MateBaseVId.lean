import Formal.SHIGURE.Part5.Transport.MateBaseId

/-!
# 定理15.2　混合底圏の垂直恒等正方形

## Implementation notes

左右の辺を恒等関手から命題14.6c の恒等射の輸送に変更する。
水平方向とは逆の順に単位子を並べ、垂直恒等正方形を標準比較に帰着する。
-/

open CategoryTheory CategoryTheory.Functor
universe u
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B : Base k}

/-- §15.1 の垂直恒等正方形。左右の恒等関手を恒等射の輸送に取り替えても
順方向の比較は垂直恒等正方形と整合する。 -/
theorem mixedIso_vId (q : A ⟶ B) :
    whiskerLeft (push q) (Base.ident B).inv ≫
      (mixedIso (𝟙 A) q q (𝟙 B) (by rw [Category.id_comp, Category.comp_id])).hom =
    (TwoSquare.vId (push q)).natTrans ≫ whiskerRight (Base.ident A).inv (push q) := by
  have unitors : (TwoSquare.vId (push q)).natTrans =
      (rightUnitor (push q) ≪≫ (leftUnitor (push q)).symm).hom := by
    apply NatTrans.ext
    funext X
    exact (Category.id_comp (𝟙 ((push q).obj X))).symm
  rw [unitors]
  suffices isoWhiskerLeft (push q) (Base.ident B).symm ≪≫
      mixedIso (𝟙 A) q q (𝟙 B) (by rw [Category.id_comp, Category.comp_id]) =
    (rightUnitor (push q) ≪≫ (leftUnitor (push q)).symm) ≪≫
      isoWhiskerRight (Base.ident A).symm (push q) from congrArg Iso.hom this
  rw [ident_eq_canonical, ident_eq_canonical, mixedIso_eq_canonical,
    canonical_left (adj q), canonical_right (adj q)]
  simp only [canonical_symm, before (adj q), after _ _ _ (adj q), canonical_trans]

end SHIGURE.Transport.Beck
