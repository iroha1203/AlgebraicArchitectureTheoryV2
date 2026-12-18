import Formal.SHIGURE.Part5.Transport.GlobalFamily
import Mathlib.CategoryTheory.Products.Basic

/-!
# 構成14.4　元の担体に載った全テストの値構造

## Implementation notes

実際の担体射を先に決め、全テストで演算と定数を保つことを値の部分構造で要求する。
テストごとの射を別の写像で置き換えられないよう、担体を評価する関手との
可換式に、名前だけでなく各成分の写像も含める。
-/

open CategoryTheory
universe u c d v
noncomputable section
namespace SHIGURE.Transport.Exact

variable {C : Type c} [Category.{d} C] {T : Type v} {I : Type u}

/-- 値対象と全テスト上の演算を同じ担体上に載せる。 -/
structure Tested (I : Type u) (F : T → C ⥤ Type u) where
  /-- 実際の層または加群層の族。 -/
  family : ValueFamily I C
  /-- 各テストにおける値の演算と定数。 -/
  data : T → Values I
  /-- 名前と評価された担体の一致。 -/
  agrees (s : T) : (ValueFamily.evaluate (F s)).obj family =
    (ValueFamily.underlying I).obj (data s)

namespace Tested

variable {F : T → C ⥤ Type u} {X Y Z : Tested I F}

/-- 担体上で一つの射を持ち、全てのテストで値の演算も保つ。 -/
structure Hom (X Y : Tested I F) where
  /-- 全てのテストに共通の担体射。 -/
  arrow : X.family ⟶ Y.family
  /-- 各テストでの値の構造保存射。 -/
  read : ∀ s, X.data s ⟶ Y.data s
  /-- 同じ担体射の評価である。 -/
  square (s : T) : (ValueFamily.evaluate (F s)).map arrow ≫ eqToHom (Y.agrees s) =
    eqToHom (X.agrees s) ≫ (ValueFamily.underlying I).map (read s)

/-- 元の射とテストでの評価の一致。 -/
@[ext] theorem Hom.ext {f g : Hom X Y} (e : f.arrow = g.arrow)
    (h : ∀ s, f.read s = g.read s) : f = g := by
  cases f
  cases g
  cases e
  congr 1
  exact funext h

/-- 恒等と合成の整合は担体を評価する関手の法則から得る。 -/
instance : Category (Tested I F) where
  Hom := Hom
  id X := ⟨𝟙 X.family,fun _ => 𝟙 _,fun _ => by simp⟩
  comp f g := ⟨f.arrow ≫ g.arrow,fun s => f.read s ≫ g.read s,fun s => by
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,Category.assoc,
      g.square,← Category.assoc,f.square,Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) fun _ => Category.id_comp _
  comp_id _ := Hom.ext (Category.comp_id _) fun _ => Category.comp_id _
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) fun _ => Category.assoc _ _ _

variable (I F)

/-- 一つのテストで値の構造と写像を読む。 -/
def atTest (s : T) : Tested I F ⥤ Values I where
  obj A := A.data s
  map f := f.read s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 全テストで用いる共通の担体射を読む。 -/
def carriers : Tested I F ⥤ ValueFamily I C where
  obj A := A.family
  map f := f.arrow
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 指定テストでは値の全構造を、係数では元の担体と射を指定する。 -/
def probe (s : T) : Tested I F ⥤ Values I × (I → C) :=
  (atTest I F s).prod' (carriers I F ⋙ ValueFamily.coefficients I C)

end Tested
end SHIGURE.Transport.Exact
