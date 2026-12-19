import Formal.SHIGURE.Part5.Transport.CompatibilityBoth

/-!
# 構成14.10c　固定同定の方形と係数関手の像

## Implementation notes

固定部分に限った表示変更は両側の比較の自然性から同定全体に作用する。
-/

open CategoryTheory
universe v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {K : Type v} [Category.{w} K] {A : Type*} [Category A]
open CategoryTheory.Functor

/-- 表示の同型は固定同定と両側で整合する。 -/
theorem across_natural {F G : Sides K ⥤ A} (e : F ≅ G) :
    across F ≪≫ isoWhiskerLeft (side true) e =
      isoWhiskerLeft (side false) e ≪≫ across G := by
  apply Iso.ext
  apply NatTrans.ext
  funext i
  exact e.hom.naturality (bridge i).hom

/-- 表示の両側をそれぞれ元の固定部分に結び直す。 -/
theorem across_input {X Y : K ⥤ A} (α : X ≅ Y) {G : Sides K ⥤ A} (e : both α ≅ G) :
    α ≪≫ ((eqToIso (both_right α)).symm ≪≫ isoWhiskerLeft (side true) e) =
      ((eqToIso (both_left α)).symm ≪≫ isoWhiskerLeft (side false) e) ≪≫ across G := by
  have h := across_natural e
  rw [both_across] at h
  have a := congrArg (fun t => (eqToIso (both_left α)).symm ≪≫ t) h
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc] using a

/-- 固定先と元の図式を一緒に係数関手で送った同定の可換式。 -/
theorem across_image {X Y : K ⥤ A} (α : X ≅ Y) {G : Sides K ⥤ A}
    (e : both α ≅ G) {B : Type*} [Category B] (T : A ⥤ B) :
    isoWhiskerRight α T ≪≫
      isoWhiskerRight ((eqToIso (both_right α)).symm ≪≫ isoWhiskerLeft (side true) e) T =
    isoWhiskerRight ((eqToIso (both_left α)).symm ≪≫ isoWhiskerLeft (side false) e) T ≪≫
      across (G ⋙ T) := by
  have h := congrArg (fun t => isoWhiskerRight t T) (across_input α e)
  simpa only [isoWhiskerRight_trans, across_map] using h

end SHIGURE.Transport.Constraint.Compatibility.Supported
