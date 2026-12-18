import Formal.SHIGURE.Part5.Transport.ExactFiber

/-!
# 構成14.4　指定テストでの値表示を保つ全体の同定

## Implementation notes

指定テストで見た射が同じでも、層全体での射は異なり得る。
実現の値と底の値を元の圏で同定し、その表示をテストで評価すると
すでに指定した同定になることを要求する。射には一つの実現射だけを使う。
-/

open CategoryTheory
universe u v w z j h c d
noncomputable section
namespace SHIGURE.Transport.Exact

variable {E : Type v} [Category.{w} E] {J : Type j} [Category.{h} J]
  {C : Type c} [Category.{d} C] {V : Type u} [Category.{z} V]

/-- 実現の値を底の値と同定し、指定テストでの表示も保つ。 -/
structure Framed (p : E ⥤ J) (H : E ⥤ C) (O : J ⥤ C) (R : C ⥤ V)
    (t : H ⋙ R ≅ (p ⋙ O) ⋙ R) where
  /-- テストで値・事実を指定した実現。 -/
  obj : E
  /-- 値の元の圏での同定。 -/
  frame : H.obj obj ≅ O.obj (p.obj obj)
  /-- テストでの指定値の表示と一致する。 -/
  agrees : R.map frame.hom = t.hom.app obj

namespace Framed
variable {p : E ⥤ J} {H : E ⥤ C} {O : J ⥤ C} {R : C ⥤ V}
  {t : H ⋙ R ≅ (p ⋙ O) ⋙ R} {X Y Z : Framed p H O R t}

/-- 値対象全体の上で指定写像と可換な実現射。 -/
structure Hom (X Y : Framed p H O R t) where
  /-- 与えたテストでの指定も保つ射。 -/
  arrow : X.obj ⟶ Y.obj
  /-- 底の同じ射を通じて、元の値対象の上で比較する。 -/
  square : H.map arrow ≫ Y.frame.hom = X.frame.hom ≫ O.map (p.map arrow)

/-- 実現射が等しければ同じ射。 -/
@[ext] theorem Hom.ext {f g : Hom X Y} (e : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  congr

/-- 元の圏での可換条件は恒等・合成で保たれる。 -/
instance : Category (Framed p H O R t) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.arrow ≫ g.arrow, by
    rw [H.map_comp, p.map_comp, O.map_comp, Category.assoc, g.square,
      ← Category.assoc, f.square, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (t)

/-- 値の同定を忘れ、指定テストでの読み取りを残す。 -/
def forget : Framed p H O R t ⥤ E where
  obj X := X.obj
  map f := f.arrow
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 値の同定を課した実現から許可圏への射影。 -/
abbrev projection := forget t ⋙ p

end Framed
end SHIGURE.Transport.Exact
