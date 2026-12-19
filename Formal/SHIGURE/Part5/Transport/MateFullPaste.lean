import Formal.SHIGURE.Part5.Transport.MateFull

/-!
# 第15章 §15.1　完全な reading の順方向の比較と正方形の合成

## Implementation notes

合成辺の標準射には `together` を取り、二段の関手との比較を `sequential` で表す。
各正方形の直接の持ち上げは独立に選ぶ。全体圏の標準射の式で内部の辺が消える。
-/

open CategoryTheory
open SHIGURE.Transport.Exact

noncomputable section
namespace SHIGURE.Transport.Beck

variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b c d e f : N}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}
  (P : FiberLift π p) (Q : FiberLift π q) (S : FiberLift π s) (T : FiberLift π t)
  (K : FiberLift π (p ≪≫ s)) (h : p ≪≫ s = q ≪≫ t)

/-- 命題14.6 で合成辺に取る標準射を、二辺の標準射で読む。 -/
private theorem together_iso (X : π.Fiber a) :
    (P.together S).iso X = P.iso X ≪≫ S.iso (P.obj X) := rfl

/-- §15.1 の水平合成。上下の合成辺を二段の輸送と同定すると外周の比較を得る。 -/
theorem fullIso_hComp {q' : c ≅ e} {s' : d ≅ f} {t' : e ≅ f}
    (Q' : FiberLift π q') (S' : FiberLift π s') (T' : FiberLift π t')
    (K' : FiberLift π (t ≪≫ s')) (h' : t ≪≫ s' = q' ≪≫ t')
    (L : FiberLift π (p ≪≫ s ≪≫ s')) :
    ((Q.sequential Q').hom ◫ 𝟙 T'.functor) ≫
        (fullIso P (Q.together Q') (S.together S') T' L
          (by rw [← Iso.trans_assoc, h, Iso.trans_assoc, h', Iso.trans_assoc])).hom =
      (TwoSquare.hComp (TwoSquare.mk _ _ _ _ (fullIso P Q S T K h).hom)
        (TwoSquare.mk _ _ _ _ (fullIso T Q' S' T' K' h').hom)).natTrans ≫
          (𝟙 P.functor ◫ (S.sequential S').hom) := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, NatTrans.hcomp_id_app, NatTrans.id_hcomp_app]
  change T'.functor.map (𝟙 (Q'.obj (Q.obj X))) ≫
      (fullIso P (Q.together Q') (S.together S') T' L
        (by rw [← Iso.trans_assoc, h, Iso.trans_assoc, h', Iso.trans_assoc])).hom.app X =
    (𝟙 _ ≫ (fullIso T Q' S' T' K' h').hom.app (Q.obj X) ≫ 𝟙 _ ≫
      S'.functor.map ((fullIso P Q S T K h).hom.app X) ≫ 𝟙 _) ≫ 𝟙 _
  rw [T'.functor.map_id (Q'.obj (Q.obj X))]
  simp only [Category.id_comp, Category.comp_id]
  apply Subtype.ext
  change _ = ((fullIso T Q' S' T' K' h').hom.app (Q.obj X)).val ≫
    (S'.functor.map ((fullIso P Q S T K h).hom.app X)).val
  simp only [fullIso_hom_app_val, together_iso, Iso.trans_inv, Iso.trans_hom,
    FiberLift.functor_map_val, Functor.comp_obj, FiberLift.functor_obj, Category.assoc,
    Iso.hom_inv_id_assoc]
  rfl

/-- §15.1 の垂直合成。左右の合成辺を二段の輸送と同定すると外周の比較を得る。 -/
theorem fullIso_vComp {p' : b ≅ e} {s' : e ≅ f} {t' : d ≅ f}
    (P' : FiberLift π p') (S' : FiberLift π s') (T' : FiberLift π t')
    (K' : FiberLift π (p' ≪≫ s')) (h' : p' ≪≫ s' = s ≪≫ t')
    (L : FiberLift π ((p ≪≫ p') ≪≫ s')) :
    (𝟙 Q.functor ◫ (T.sequential T').hom) ≫
        (fullIso (P.together P') Q S' (T.together T') L
          (by rw [Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc])).hom =
      (TwoSquare.vComp (TwoSquare.mk _ _ _ _ (fullIso P Q S T K h).hom)
        (TwoSquare.mk _ _ _ _ (fullIso P' S S' T' K' h').hom)).natTrans ≫
          ((P.sequential P').hom ◫ 𝟙 S'.functor) := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, NatTrans.hcomp_id_app, NatTrans.id_hcomp_app]
  change 𝟙 _ ≫ (fullIso (P.together P') Q S' (T.together T') L
        (by rw [Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc])).hom.app X =
    (𝟙 _ ≫ T'.functor.map ((fullIso P Q S T K h).hom.app X) ≫ 𝟙 _ ≫
      (fullIso P' S S' T' K' h').hom.app (P.obj X) ≫ 𝟙 _) ≫ S'.functor.map (𝟙 (P'.obj (P.obj X)))
  rw [S'.functor.map_id (P'.obj (P.obj X)), Category.comp_id]
  simp only [Category.id_comp]
  apply Subtype.ext
  change _ = ((T'.functor.map ((fullIso P Q S T K h).hom.app X)).val ≫
    ((fullIso P' S S' T' K' h').hom.app (P.obj X)).val) ≫ 𝟙 _
  rw [Category.comp_id]
  simp only [fullIso_hom_app_val, together_iso, Iso.trans_inv, Iso.trans_hom,
    FiberLift.functor_map_val, Functor.comp_obj, FiberLift.functor_obj, Category.assoc,
    Iso.hom_inv_id_assoc]
  rfl

end SHIGURE.Transport.Beck
