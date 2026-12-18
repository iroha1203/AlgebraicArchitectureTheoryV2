import Formal.SHIGURE.Part5.Transport.RecordDiagram
import Mathlib.CategoryTheory.Elements

/-!
# 系14.5a　証人を保つ比較

## Implementation notes

一般の比較は終域の証人を一意に決めない。特に写像を選んだ記録では、
比較射との可換式を満たす全ての証人を許す。証人の型の同定を使うのは
図式の同型を運ぶときに限る。比較の間の合成は元の図式で計算する。
-/

open CategoryTheory
universe u v r
noncomputable section
namespace SHIGURE.Transport.Exact

/-- 図式の証人とその保存条件。保存条件は図式の比較射を固定しても関係でよい。 -/
structure Witnesses (D : Type u) [Category.{v} D] where
  /-- 各図式の証人の型。 -/
  obj : D → Type r
  /-- 指定された比較のもとで二つの証人が整合する条件。 -/
  keeps {X Y : D} : (X ⟶ Y) → obj X → obj Y → Prop
  /-- 同一の証人は恒等射で比較できる。 -/
  unit {X : D} (x : obj X) : keeps (𝟙 X) x x
  /-- 比較射の合成も証人を保つ。 -/
  comp {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} {x : obj X} {y : obj Y} {z : obj Z} :
    keeps f x y → keeps g y z → keeps (f ≫ g) x z
  /-- 図式の同型による証人の型の同定。 -/
  transport {X Y : D} : (X ≅ Y) → obj X ≃ obj Y
  /-- 同定は順方向で証人を保つ。 -/
  forward {X Y : D} (i : X ≅ Y) (x : obj X) : keeps i.hom x (transport i x)
  /-- 同定の逆も証人を保つ。 -/
  backward {X Y : D} (i : X ≅ Y) (x : obj X) : keeps i.inv (transport i x) x

namespace Witnesses
variable {D : Type u} [Category.{v} D] (W : Witnesses.{u,v,r} D)

/-- 図式と証人の対。 -/
structure Elements where
  /-- 証人を付ける前の図式。 -/
  fst : D
  /-- 選んだ証人。 -/
  snd : W.obj fst

/-- 証人を保つ全ての比較の圏。 -/
instance : Category W.Elements where
  Hom X Y := { f : X.fst ⟶ Y.fst // W.keeps f X.snd Y.snd }
  id X := ⟨𝟙 _, W.unit X.snd⟩
  comp f g := ⟨f.val ≫ g.val,W.comp f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- 付随する証人を忘れる。 -/
def forget : W.Elements ⥤ D where
  obj X := X.fst
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 点や値グラフを証人にする場合は値の像との一致で比較する。 -/
def points (F : D ⥤ Type r) : Witnesses D where
  obj := F.obj
  keeps f x y := F.map f x = y
  unit x := FunctorToTypes.map_id_apply F x
  comp {X Y Z f g x y z} h k := by
    rw [FunctorToTypes.map_comp_apply,h,k]
  transport i := (F.mapIso i).toEquiv
  forward _ _ := rfl
  backward i x := (F.mapIso i).toEquiv.left_inv x

end Witnesses
end SHIGURE.Transport.Exact
