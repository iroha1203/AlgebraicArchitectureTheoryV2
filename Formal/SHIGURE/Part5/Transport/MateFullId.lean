import Formal.SHIGURE.Part5.Transport.MateFull

/-!
# 第15章 §15.1　完全な reading の順方向の比較と恒等正方形

## Implementation notes

恒等底射の持ち上げには `FiberLift.trivial` を含む任意の座標を許す。
命題14.6 の恒等比較により、標準の恒等関手をもつ正方形と比較する。
-/

open CategoryTheory
open SHIGURE.Transport.Exact

noncomputable section
namespace SHIGURE.Transport.Beck

variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b : N}
  {p : a ≅ b} (P : FiberLift π p)
  (I : FiberLift π (Iso.refl a)) (J : FiberLift π (Iso.refl b))

/-- §15.1 の水平恒等。上下の恒等辺の座標を命題14.6 の比較で揃える。 -/
theorem fullIso_hId (K : FiberLift π (p ≪≫ Iso.refl b)) :
    (I.identityComparison.inv ◫ 𝟙 P.functor) ≫
        (fullIso P I J P K (by rw [Iso.trans_refl, Iso.refl_trans])).hom =
      (TwoSquare.hId P.functor).natTrans ≫ (𝟙 P.functor ◫ J.identityComparison.inv) := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, NatTrans.hcomp_id_app, NatTrans.id_hcomp_app]
  change _ = 𝟙 _ ≫ J.identityComparison.inv.app (P.obj X)
  rw [Category.id_comp]
  apply Subtype.ext
  change ((P.iso X).inv ≫ (I.iso X).hom ≫ (P.iso (I.obj X)).hom) ≫
      ((fullIso P I J P K (by rw [Iso.trans_refl, Iso.refl_trans])).hom.app X).val =
    (J.iso (P.obj X)).hom
  simp only [fullIso_hom_app_val, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- §15.1 の垂直恒等。左右の恒等辺の座標を命題14.6 の比較で揃える。 -/
theorem fullIso_vId (K : FiberLift π (Iso.refl a ≪≫ p)) :
    (𝟙 P.functor ◫ J.identityComparison.inv) ≫
        (fullIso I P P J K (by rw [Iso.trans_refl, Iso.refl_trans])).hom =
      (TwoSquare.vId P.functor).natTrans ≫ (I.identityComparison.inv ◫ 𝟙 P.functor) := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, NatTrans.hcomp_id_app, NatTrans.id_hcomp_app]
  change _ = 𝟙 _ ≫ P.functor.map (I.identityComparison.inv.app X)
  rw [Category.id_comp]
  apply Subtype.ext
  change (J.iso (P.obj X)).hom ≫
      ((fullIso I P P J K (by rw [Iso.trans_refl, Iso.refl_trans])).hom.app X).val =
    (P.iso X).inv ≫ (I.iso X).hom ≫ (P.iso (I.obj X)).hom
  rw [fullIso_hom_app_val, Iso.hom_inv_id_assoc]

end SHIGURE.Transport.Beck
