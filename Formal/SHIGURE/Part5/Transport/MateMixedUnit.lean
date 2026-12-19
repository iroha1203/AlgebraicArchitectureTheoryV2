import Formal.SHIGURE.Part5.Transport.MateBaseVId
import Formal.SHIGURE.Part5.Transport.MateIdentity

/-!
# 定理15.2　混合正方形の恒等辺

## Implementation notes

底圏の恒等射に選ばれた関手と恒等関手を、命題14.6c の恒等比較で結ぶ。
-/

open CategoryTheory CategoryTheory.Functor
universe u
noncomputable section
namespace SHIGURE.Transport.Beck
open Multilinear.Mixed
open Multilinear.Mixed.Base

variable {k : Type u} [CommRing k] {A B C E F G : Base k}
  (p : A ⟶ B)

/-- 上下が恒等射なら mate は制限の恒等比較。 -/
theorem mixed_h_unit :
    (𝟙 (pull p) ◫ (Base.ident A).inv) ≫
        mixedMap p (𝟙 A) (𝟙 B) p (by rw [Category.comp_id, Category.id_comp]) =
      (TwoSquare.vId (pull p)).natTrans ≫ ((Base.ident B).inv ◫ 𝟙 (pull p)) := by
  refine h_unit (adj p) (Base.ident A).inv (Base.ident B).inv
    (τ := (mixedIso p (𝟙 A) (𝟙 B) p (by rw [Category.comp_id, Category.id_comp])).hom) ?_
  rw [hcomp_id, id_hcomp]
  exact mixedIso_hId p

/-- 左右が恒等射なら mate は順方向の恒等比較。 -/
theorem mixed_v_unit :
    ((rightIso Adjunction.id (adj (𝟙 A)) (Base.ident A).symm).hom ◫ 𝟙 (push p)) ≫
        mixedMap (𝟙 A) p p (𝟙 B) (by rw [Category.id_comp, Category.comp_id]) =
      (TwoSquare.hId (push p)).natTrans ≫
        (𝟙 (push p) ◫ (rightIso Adjunction.id (adj (𝟙 B)) (Base.ident B).symm).hom) := by
  refine v_unit (adj (𝟙 A)) (adj (𝟙 B)) (Base.ident A).symm (Base.ident B).symm
    (τ := (mixedIso (𝟙 A) p p (𝟙 B) (by rw [Category.id_comp, Category.comp_id])).hom) ?_
  rw [id_hcomp, hcomp_id]
  exact mixedIso_vId p

end SHIGURE.Transport.Beck
