import Formal.SHIGURE.Part5.Transport.MateComplete

/-!
# 設定15.1・定理15.2　完全な reading における順方向の比較と座標変更

## Implementation notes

命題14.6 の比較の成分を全体圏で読む。直接の輸送の標準射が消えるので、
四辺の標準射と直接の標準射をそれぞれ独立に選び直してもよい。
-/

open CategoryTheory
open SHIGURE.Transport.Exact

noncomputable section
namespace SHIGURE.Transport.Beck

variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b c d : N}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}
  (P : FiberLift π p) (Q : FiberLift π q) (S : FiberLift π s) (T : FiberLift π t)
  (K : FiberLift π (p ≪≫ s)) (h : p ≪≫ s = q ≪≫ t)

/-- 命題14.6 の合成比較の逆を、三つの標準射に分解する。 -/
private theorem comparison_inv_val (X : π.Fiber a) :
    ((P.comparison S K).inv.app X).val =
      (K.iso X).inv ≫ (P.iso X).hom ≫ (S.iso (P.obj X)).hom := by
  change ((K.iso X).inv ≫ (P.iso X).hom ≫ (S.iso (P.obj X)).hom) ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- 設定15.1 の順方向の比較の成分。命題14.6 の二つの比較から直接の座標が消える。 -/
theorem fullIso_hom_app_val (X : π.Fiber a) :
    ((fullIso P Q S T K h).hom.app X).val =
      (T.iso (Q.obj X)).inv ≫ (Q.iso X).inv ≫ (P.iso X).hom ≫ (S.iso (P.obj X)).hom := by
  change ((Q.comparisonOfEq T K h.symm).hom.app X).val ≫
    ((P.comparison S K).inv.app X).val = _
  rw [FiberLift.comparisonOfEq_val, comparison_inv_val]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- 構成14.4 の二辺の座標変更を水平合成し、全体圏で標準射の式に直す。 -/
private theorem compareIso_hcomp_val (P' : FiberLift π p) (S' : FiberLift π s)
    (X : π.Fiber a) :
    (((P.compareIso P').hom ◫ (S.compareIso S').hom).app X).val =
      (S.iso (P.obj X)).inv ≫ (P.iso X).inv ≫ (P'.iso X).hom ≫ (S'.iso (P'.obj X)).hom := by
  change ((S.compareIso S').hom.app (P.obj X)).val ≫
      (S'.functor.map ((P.compareIso P').hom.app X)).val = _
  simp only [FiberLift.compareIso_hom_app_val, FiberLift.functor_map_val, FiberLift.functor_obj,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- 定理15.2 の座標変更の順方向の可換式。四辺と直接の輸送を独立に変更できる。 -/
theorem fullIso_compare (P' : FiberLift π p) (Q' : FiberLift π q)
    (S' : FiberLift π s) (T' : FiberLift π t) (K' : FiberLift π (p ≪≫ s)) :
    ((Q.compareIso Q').hom ◫ (T.compareIso T').hom) ≫ (fullIso P' Q' S' T' K' h).hom =
      (fullIso P Q S T K h).hom ≫ ((P.compareIso P').hom ◫ (S.compareIso S').hom) := by
  apply NatTrans.ext
  funext X
  apply Subtype.ext
  change (((Q.compareIso Q').hom ◫ (T.compareIso T').hom).app X).val ≫
      ((fullIso P' Q' S' T' K' h).hom.app X).val =
    ((fullIso P Q S T K h).hom.app X).val ≫
      (((P.compareIso P').hom ◫ (S.compareIso S').hom).app X).val
  simp only [compareIso_hcomp_val, fullIso_hom_app_val, Category.assoc, Iso.hom_inv_id_assoc]

end SHIGURE.Transport.Beck
