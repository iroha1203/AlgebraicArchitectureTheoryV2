import Formal.SHIGURE.Part5.Transport.GlobalRead

/-!
# 構成14.4　元の担体と全テストの読み取りの整合

## Implementation notes

担体と各テストの評価を比較し、両者が同一の原始射に作用することを要求する。
固定係数についても担体族から取り出した関手が指定した関手と一致する。
-/

open CategoryTheory Opposite
universe u v w j h c d z
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} {T : Type z}
  {C : Type c} [Category.{d} C]

/-- 同じ実現から元の値対象、全テストでの値の部分構造、固定係数を比較する。 -/
structure Match (F : T → C ⥤ Type u) (D : T → Row r M) (G : Carrier M (I → C)) where
  /-- 全ての値 sort を読む。 -/
  output : Output r M C
  /-- 原始名を変えず、テストで得る担体は実現の値担体になる。 -/
  same (t : T) (X : TotalModel M) :
    (ValueFamily.evaluate (F t)).obj (output.total.obj X) =
      (ValueFamily.underlying I).obj ((D t).evaluation.display.values.obj X)
  /-- 各モデルの射を評価すると値の構造保存射になる。 -/
  square (t : T) {X Y : TotalModel M} (f : X ⟶ Y) :
    (ValueFamily.evaluate (F t)).map (output.total.map f) ≫ eqToHom (same t Y) =
      eqToHom (same t X) ≫ (ValueFamily.underlying I).map ((D t).evaluation.display.values.map f)
  /-- 係数の担体はもとの固定した族。 -/
  coeff (X : TotalModel M) :
    (ValueFamily.coefficients I C).obj (output.total.obj X) = G.total.obj X
  /-- 係数の写像も一致する。 -/
  scalar {X Y : TotalModel M} (f : X ⟶ Y) :
    (ValueFamily.coefficients I C).map (output.total.map f) ≫ eqToHom (coeff Y) =
      eqToHom (coeff X) ≫ G.total.map f

variable {F : T → C ⥤ Type u} {D : T → Row r M} {G : Carrier M (I → C)}
  (A : Match F D G)

/-- 同じ射で全てのテストと元の担体を取り出す。 -/
def Match.read : TotalModel M ⥤ Tested I F where
  obj X := ⟨A.output.total.obj X,fun t => (D t).evaluation.display.values.obj X,fun t => A.same t X⟩
  map f := ⟨A.output.total.map f,fun t => (D t).evaluation.display.values.map f,fun t => A.square t f⟩
  map_id _ := Tested.Hom.ext (A.output.total.map_id _) fun t =>
    (D t).evaluation.display.values.map_id _
  map_comp _ _ := Tested.Hom.ext (A.output.total.map_comp _ _) fun t =>
    (D t).evaluation.display.values.map_comp _ _

/-- 固定係数と指定 Atom を持つ実現の全テストでの値。 -/
abbrev Match.actual (t : T) (N : I → C) : ((D t).Fixed G N) ⥤ Tested I F :=
  Functor.Fiber.fiberInclusion ⋙ Reading.forget _ _ _ ⋙ Total.underlying _ _ ⋙ A.read

end SHIGURE.Transport.Exact.Row
