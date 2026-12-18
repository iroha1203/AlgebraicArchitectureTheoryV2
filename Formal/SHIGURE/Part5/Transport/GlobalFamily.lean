import Formal.SHIGURE.Part5.Transport.ExactValues
import Mathlib.CategoryTheory.Pi.Basic

/-!
# 構成14.4　値 sort ごとの層と加群層の族

## Implementation notes

値 sort の集合は理論によって異なる。許可射の名前対応を添字の写像に使い、
各成分は元の担体の圏の射として合成する。係数族だけは一定の添字で取り出せる。
-/

open CategoryTheory
universe u c d z v
noncomputable section
namespace SHIGURE.Transport.Exact

/-- 値の演算の表示に使う担体を、指定された圏の対象として束ねる。 -/
structure ValueFamily (I : Type u) (C : Type c) where
  /-- 値 sort と原始宣言。 -/
  lang : Vocabulary I
  /-- 値 sort ごとの担体。 -/
  carrier : lang.V.SortType → C

namespace ValueFamily
variable {I : Type u} {C : Type c} [Category.{d} C] {D : Type v} [Category.{z} D]
  {X Y Z : ValueFamily I C}

/-- 原始名に沿って値対象を送る射。 -/
structure Hom (X Y : ValueFamily I C) where
  /-- 宣言と値 sort の対応。 -/
  lang : Vocabulary.Hom X.lang Y.lang
  /-- 値 sort の元の圏での写像。 -/
  map : ∀ s, X.carrier s ⟶ Y.carrier (lang.values.onSort s)

/-- 異なる名前対応の上でも各値成分を比べられる。 -/
@[ext] theorem Hom.ext {f g : Hom X Y} (e : f.lang = g.lang)
    (h : ∀ s, HEq (f.map s) (g.map s)) : f = g := by
  cases f
  cases g
  cases e
  congr 1
  exact funext fun s => eq_of_heq (h s)

/-- 各担体の恒等射。 -/
def identity (A : ValueFamily I C) : Hom A A :=
  ⟨Vocabulary.identity _,fun s => 𝟙 (A.carrier s)⟩

/-- 一つ目の名前対応の行き先で二つ目の射を読む。 -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨Vocabulary.comp f.lang g.lang,fun s => f.map s ≫ g.map (f.lang.values.onSort s)⟩

/-- 値対象の射の成分ごとの合成。 -/
instance : Category (ValueFamily I C) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp _ := Hom.ext rfl fun _ => heq_of_eq (Category.id_comp _)
  comp_id _ := Hom.ext rfl fun _ => heq_of_eq (Category.comp_id _)
  assoc f g h := Hom.ext rfl fun s => heq_of_eq (Category.assoc (f.map s)
    (g.map (f.lang.values.onSort s)) (h.map (g.lang.values.onSort (f.lang.values.onSort s))))

/-- 各値対象を同じテストで評価する。 -/
def evaluate (F : C ⥤ D) : ValueFamily I C ⥤ ValueFamily I D where
  obj A := ⟨A.lang,F.obj ∘ A.carrier⟩
  map f := ⟨f.lang, fun s => F.map (f.map s)⟩
  map_id _ := Hom.ext rfl fun _ => heq_of_eq (F.map_id _)
  map_comp _ _ := Hom.ext rfl fun _ => heq_of_eq (F.map_comp _ _)

/-- 係数の元の担体だけを同じ添字で読み取る。 -/
def coefficients (I : Type u) (C : Type c) [Category.{d} C] :
    ValueFamily I C ⥤ (I → C) where
  obj X := X.carrier ∘ X.lang.coeff
  map {X Y} f i := f.map (X.lang.coeff i) ≫ eqToHom (congrArg Y.carrier (f.lang.coeff i))
  map_id X := by
    funext i
    exact Category.id_comp _
  map_comp {X Y Z} f g := by
    funext i
    have align (s s' : Y.lang.V.SortType) (p : s = s') :
        eqToHom (congrArg Y.carrier p) ≫ g.map s' =
          g.map s ≫ eqToHom (congrArg (Z.carrier ∘ g.lang.values.onSort) p) := by
      cases p
      simp
    change (f.map _ ≫ g.map _) ≫ eqToHom _ =
      (f.map _ ≫ eqToHom _) ≫ g.map _ ≫ eqToHom _
    rw [Category.assoc,Category.assoc,← Category.assoc (eqToHom _),align,Category.assoc,eqToHom_trans]
    exact f.lang.coeff i

/-- テストでの値の部分構造から、同じ値 sort と担体写像を残す。 -/
def underlying (I : Type u) : Values I ⥤ ValueFamily I (Type u) where
  obj A := ⟨A.lang,A.data.carrier⟩
  map f := ⟨f.lang,fun s => asHom (f.w.onSort s)⟩
  map_id A := by
    refine Hom.ext rfl fun s => heq_of_eq ?_
    ext x
    exact overId_apply (StructureMap.id _) s x
  map_comp f g := by
    refine Hom.ext rfl fun s => heq_of_eq ?_
    ext x
    exact overComp_apply _ _ _ _ s x

end ValueFamily
end SHIGURE.Transport.Exact
