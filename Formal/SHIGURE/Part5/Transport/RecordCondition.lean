import Formal.SHIGURE.Part5.Transport.RecordLift
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# 系14.5a　運んだ証人に対する条件

## Implementation notes

全ての比較で動く型には証人の候補だけを入れてもよい。可換式や入力の指定など
対象での条件を別に課す場合、必要なのは同型による保存である。
条件の付いた対象の間では、候補を保つ全ての記録射を用いる。
-/

open CategoryTheory
universe u v w z i j r
noncomputable section
namespace SHIGURE.Transport.Exact.Record

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {J : Type i} [Category.{j} J] {W : Witnesses.{_,_,r} (Diagram p J)}
  (P : ObjectProperty W.Elements) [P.IsClosedUnderIsomorphisms]
  {a b : B} {e : a ≅ b} (F : FiberLift p e)

/-- 記録に対する条件のもとで証人の輸送とその逆を構成する。 -/
def checked : FiberLift (P.ι ⋙ projection W) e where
  obj X :=
    let Y : (projection W).Fiber a := ⟨X.val.obj,X.property⟩
    ⟨⟨((lift W F).obj Y).val,P.prop_of_iso ((lift W F).iso Y) X.val.property⟩,
      ((lift W F).obj Y).property⟩
  iso X := P.isoMk ((lift W F).iso ⟨X.val.obj,X.property⟩)
  over X := by
    let Y : (projection W).Fiber a := ⟨X.val.obj,X.property⟩
    letI := (lift W F).over Y
    exact IsHomLift.of_fac' _ _ _ X.property ((lift W F).obj Y).property
      (IsHomLift.fac' (projection W) e.hom ((lift W F).iso Y).hom)

/-- 条件付きの記録を忘れても標準射は変わらず、どちらの圏でも強い。 -/
theorem checked_tower (X : (P.ι ⋙ projection W).Fiber a) :
    let m := ((checked P F).iso X).hom
    P.ι.map m = ((lift W F).iso ⟨X.val.obj,X.property⟩).hom ∧
    Ariadne.Strong P.ι m ∧ Ariadne.Strong (projection W) (P.ι.map m) ∧
      Ariadne.Strong (P.ι ⋙ projection W) m :=
  ⟨rfl,Ariadne.Strong.iso _ ((checked P F).iso X),
    Ariadne.Strong.iso _ ((lift W F).iso ⟨X.val.obj,X.property⟩),
    Ariadne.Strong.iso _ ((checked P F).iso X)⟩

end SHIGURE.Transport.Exact.Record
