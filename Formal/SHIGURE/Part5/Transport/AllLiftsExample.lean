import Formal.SHIGURE.Part5.Transport.AllLifts

/-!
# 第15章 §15.5　二点集合の非可逆な変更

## Implementation notes

恒等比較の両端に同じ定値冪等射を指定する。変更を二度施すと一度に等しく、像では恒等になる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Lifting

open Normalization CategoryTheory.Idempotents

namespace Two

/-- §15.5 の二点集合と一方への定値冪等射。 -/
def point : Marked (Type) := ⟨⟨Bool, fun _ => false, rfl⟩⟩

/-- §15.5 の二点上の恒等比較。 -/
def comparison : Marked.Comparison (Type) := Arrow.mk (𝟙 point)

/-- §15.5 の両端点に施す変更。定値写像は指定冪等射と可換。 -/
def collapse : point ⟶ point := ⟨point.point.p, rfl⟩

/-- §15.5 の恒等比較を保つ変更。 -/
def both : comparison ⟶ comparison :=
  Arrow.homMk' collapse collapse ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- §15.5 の一方に潰す変更は冪等。 -/
theorem idem : both ≫ both = both :=
  Arrow.hom_ext _ _ (Marked.hom_ext rfl) (Marked.hom_ext rfl)

/-- §15.5 の変更に逆射があれば冪等性から恒等になるが、左成分で true を保たない。 -/
theorem not_iso : ¬ IsIso both := by
  intro h
  have e : both = 𝟙 comparison := (cancel_mono both).mp
    (idem.trans (Category.id_comp _).symm)
  exact Bool.false_ne_true (congrFun
    (congrArg (fun a : comparison ⟶ comparison => (show Bool → Bool from a.left.f)) e) true)

/-- §15.5 の変更を構成15.6 で正規化すると恒等変更になる。 -/
theorem normalized : (Marked.normalize (Type)).map both = 𝟙 _ :=
  Arrow.hom_ext _ _ (Karoubi.hom_ext _ _ rfl) (Karoubi.hom_ext _ _ rfl)

/-- §15.5 の指定された恒等変更の 2-ファイバー内の非可逆な変更。 -/
def object : AllLifts (Marked.normalize (Type))
    (Arrow.mk (𝟙 ((Marked.normalize (Type)).obj comparison))) :=
  liftArrow _ _ (Arrow.mk both) (eqToIso (congrArg Arrow.mk normalized))

/-- §15.5 の持ち上げから変更を読み戻しても非可逆である。 -/
theorem object_not_iso : ¬ IsIso object.fst.of.hom := not_iso

end Two

end SHIGURE.Transport.Lifting
