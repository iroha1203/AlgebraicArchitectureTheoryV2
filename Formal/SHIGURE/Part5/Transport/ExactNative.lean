import Formal.SHIGURE.Part5.Transport.ExactBase

/-!
# 構成14.4　原始宣言上の実現と全構造保存射

## Implementation notes

値と指定観測を固定する前に、各名前対応に対する射を第1章の StructureMap
で表す。Law の保存は導出への健全性から従う。ここでは翻訳先の実現に対して
制限とその射を構成し、完全な対応には逆の名前でこの制限を使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I : Type u} {a b c : Vocabulary I}

/-- 対応先の実現を原始名で読み替えると、全ての必須 Law を満たす。 -/
def reduct (f : Vocabulary.Hom a b) (X : Model b.P.theory) : Model a.P.theory where
  obj := f.names.restrict X.obj
  property i := by
    apply (f.names.restrict_law_iff _ _).mpr
    obtain ⟨d⟩ := f.derives i
    exact d.sound X.obj X.property

/-- 実現と原始宣言の組。 -/
structure Native (I : Type u) where
  /-- 宣言と観測の添字。 -/
  lang : Vocabulary I
  /-- 全必須 Law を満たす実現。 -/
  model : Model lang.P.theory

namespace Native

variable {X Y Z : Native I}

/-- 値と指定 Atom の条件を課す前の全構造保存射。 -/
structure Hom (X Y : Native I) where
  /-- 原始宣言の対応。 -/
  lang : Vocabulary.Hom X.lang Y.lang
  /-- 対応する原始宣言について全ての保存条件を満たす写像族。 -/
  state : StructureMap X.model.obj (lang.names.restrict Y.model.obj)

/-- 恒等の担体写像。 -/
def identity (X : Native I) : Hom X X :=
  ⟨Vocabulary.identity _, overId (StructureMap.id _)⟩

/-- 対応先の添字で合成する。 -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨Vocabulary.comp f.lang g.lang, overComp f.lang.names g.lang.names f.state g.state⟩

/-- 原始対応と担体写像が射を決める。 -/
theorem Hom.ext {f g : Hom X Y} (l : f.lang = g.lang)
    (h : ∀ s x, HEq (f.state.onSort s x) (g.state.onSort s x)) : f = g := by
  cases f
  cases g
  cases l
  congr 1
  exact StructureMap.ext fun s x => eq_of_heq (h s x)

/-- 名前対応上の実現の圏。 -/
instance : Category (Native I) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp f := by
    refine Hom.ext rfl ?_
    intro s x
    simp only [comp, identity, overComp_apply, overId_apply]
    rfl
  comp_id f := by
    refine Hom.ext rfl ?_
    intro s x
    simp only [comp, identity, overComp_apply, overId_apply]
    rfl
  assoc f g h := by
    refine Hom.ext rfl ?_
    intro s x
    simp only [comp, overComp_apply]
    rfl

/-- 名前の対応だけを取り出す。 -/
def vocabulary (I : Type u) : Native I ⥤ Vocabulary I where
  obj X := X.lang
  map f := f.lang
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 恒等射の担体への作用。 -/
theorem id_apply (X : Native I) (s : X.lang.P.signature.SortType) (x : X.model.obj.carrier s) :
    (𝟙 X : X ⟶ X).state.onSort s x = x :=
  overId_apply (StructureMap.id X.model.obj) s x

/-- 射の合成の各担体への作用。 -/
theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (s : X.lang.P.signature.SortType)
    (x : X.model.obj.carrier s) :
    (f ≫ g).state.onSort s x = g.state.onSort (f.lang.names.onSort s) (f.state.onSort s x) :=
  overComp_apply f.lang.names g.lang.names f.state g.state s x

/-- 完全対応の逆の名前で全ての原始宣言を読み替える。 -/
def reindex (e : X.lang ≅ b) : Native I :=
  ⟨b, reduct e.inv X.model⟩

/-- 再添字づけられた実現から元の実現への射。 -/
def back (e : X.lang ≅ b) : reindex e ⟶ X :=
  ⟨e.inv, StructureMap.id _⟩

end Native
end SHIGURE.Transport.Exact
