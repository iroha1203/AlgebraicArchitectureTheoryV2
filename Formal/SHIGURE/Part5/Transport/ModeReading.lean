import Formal.SHIGURE.Part5.Transport.ExactTransport

/-!
# 構成14.4　許可された理論対応に沿う reading

## Implementation notes

設定7.1 の理論の圏から、その宣言、観測の指定および値対象を取り出す。
許可射が持つ付加データを失わないように、射影先は許可射を持つ圏のままとする。
底射の比較には、二つの宣言の同一視を含む可換式を用いる。
-/

open CategoryTheory
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {C : Type v} [Category.{w} C]

/-- 許可された底に付随する値と指定事実を備えた対象。 -/
structure Reading (r : J ⥤ Base K) (p : C ⥤ J) (D : Display I C) where
  /-- 方式の実現とその指定。 -/
  data : Total K D
  /-- 対象の底は当該の許可理論の指定と一致する。 -/
  prescribed : data.base = r.obj (p.obj data.obj)

namespace Reading

variable {r : J ⥤ Base K} {p : C ⥤ J} {D : Display I C}
  {X Y Z : Reading r p D}

/-- 許可射の上の全構造保存射。 -/
structure Hom (X Y : Reading r p D) where
  /-- 指定値と事実の可換条件を満たす。 -/
  arrow : X.data ⟶ Y.data
  /-- 許可された射に伴う宣言の対応と値写像を使う。 -/
  square : arrow.base ≫ eqToHom Y.prescribed =
    eqToHom X.prescribed ≫ r.map (p.map arrow.map)

/-- 指定付きの射で比較が決まる。 -/
@[ext] theorem Hom.ext {f g : Hom X Y} (h : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  congr

/-- 同じ許可理論の上での恒等射。 -/
def identity (X : Reading r p D) : Hom X X where
  arrow := 𝟙 _
  square := by
    change 𝟙 X.data.base ≫ _ = _ ≫ r.map (p.map (𝟙 X.data.obj))
    rw [Category.id_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- 許可射の合成の上での構造保存射の合成。 -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  arrow := f.arrow ≫ g.arrow
  square := by
    change (f.arrow.base ≫ g.arrow.base) ≫ _ = _ ≫ r.map (p.map (f.arrow.map ≫ g.arrow.map))
    rw [Category.assoc, g.square, ← Category.assoc, f.square, Category.assoc,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- 許可された底に対する全体圏。 -/
instance : Category (Reading r p D) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- 全体圏から許可された理論と射を取り出す。 -/
def projection (r : J ⥤ Base K) (p : C ⥤ J) (D : Display I C) :
    Reading r p D ⥤ J where
  obj X := p.obj X.data.obj
  map f := p.map f.arrow.map
  map_id X := p.map_id X.data.obj
  map_comp f g := p.map_comp f.arrow.map g.arrow.map

/-- 許可理論への対応を外した指定付き対象。 -/
def forget (r : J ⥤ Base K) (p : C ⥤ J) (D : Display I C) :
    Reading r p D ⥤ Total K D where
  obj X := X.data
  map f := f.arrow
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 底を合わせた同型を許可された全体圏に戻す。 -/
def iso {X Y : Reading r p D} (i : X.data ≅ Y.data)
    (h : i.hom.base ≫ eqToHom Y.prescribed =
      eqToHom X.prescribed ≫ r.map (p.map i.hom.map)) : X ≅ Y where
  hom := ⟨i.hom,h⟩
  inv := ⟨i.inv,by
    let q := (Total.projection K D).mapIso i
    let k := (Total.underlying K D ⋙ p ⋙ r).mapIso i
    change q.inv ≫ _ = _ ≫ k.inv
    change q.hom ≫ _ = _ ≫ k.hom at h
    apply (cancel_epi q.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, k.hom_inv_id,
      Category.comp_id]⟩
  hom_inv_id := Hom.ext i.hom_inv_id
  inv_hom_id := Hom.ext i.inv_hom_id

end Reading
end SHIGURE.Transport.Exact
