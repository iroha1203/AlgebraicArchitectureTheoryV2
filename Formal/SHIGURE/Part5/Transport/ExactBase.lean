import Formal.SHIGURE.Part5.Transport.ExactNames
import Formal.SHIGURE.Part5.Transport.ExactMaps

/-!
# 構成14.4　値対象とその写像を含む底圏

## Implementation notes

値に備わる演算と定数を値の署名上の構造として指定する。名前の異なる
固定係数 sort の間の恒等写像は担体を同定した上での元の等しさで表す。
射の等しさは名前の対応と値写像だけで決まる。
-/

universe u
noncomputable section
namespace SHIGURE.Transport.Exact
open CategoryTheory

variable {I : Type u}

/-- 固定する係数 sort の担体 K のもとでの reading の底。 -/
structure Base (K : I → Type u) where
  /-- 宣言、Law、観測事実の添字。 -/
  lang : Vocabulary I
  /-- 事前に定めた値対象とその演算。 -/
  data : Structure lang.V
  /-- 指定した係数 sort の担体は各底で同じである。 -/
  fixed (i : I) : data.carrier (lang.coeff i) = K i

namespace Base

variable {K : I → Type u} {a b c : Base K}

/-- 値写像は原始名の対応上の構造保存射とする。 -/
structure Hom (a b : Base K) where
  /-- 宣言の対応。 -/
  lang : Vocabulary.Hom a.lang b.lang
  /-- 全ての値対象に作用する同じ構造保存射。 -/
  w : StructureMap a.data (lang.values.restrict b.data)
  /-- 固定した係数の元をそのまま送る。 -/
  scalar (i : I) (x : a.data.carrier (a.lang.coeff i)) :
    HEq (w.onSort (a.lang.coeff i) x) x

/-- 恒等対応と値対象上の恒等射。 -/
def identity (a : Base K) : Hom a a where
  lang := Vocabulary.identity _
  w := overId (𝟙 a.data)
  scalar i x := by rw [overId_apply]; rfl

/-- 固定した添字の型を明示してから係数の恒等条件を使う。 -/
theorem Hom.scalar_at (f : Hom a b) (i : I) {s : a.lang.V.SortType}
    (hs : s = a.lang.coeff i) (x : a.data.carrier s) : HEq (f.w.onSort s x) x := by
  subst s
  exact f.scalar i x

/-- 宣言の対応と値写像をともに合成する。 -/
def comp (f : Hom a b) (g : Hom b c) : Hom a c where
  lang := Vocabulary.comp f.lang g.lang
  w := overComp f.lang.values g.lang.values f.w g.w
  scalar i x := by
    rw [overComp_apply]
    exact (g.scalar_at i (f.lang.coeff i) _).trans (f.scalar i x)

/-- 同じ原始対応上では各値写像を比べれば十分である。 -/
theorem Hom.ext {f g : Hom a b} (l : f.lang = g.lang)
    (w : ∀ s x, HEq (f.w.onSort s x) (g.w.onSort s x)) : f = g := by
  cases f
  cases g
  cases l
  congr 1
  exact StructureMap.ext fun s x => eq_of_heq (w s x)

/-- 構成14.4 の底圏。 -/
instance : Category (Base K) where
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

/-- 値対象を忘れ、Law と観測添字を含む署名を取り出す。 -/
def vocabulary (K : I → Type u) : Base K ⥤ Vocabulary I where
  obj a := a.lang
  map f := f.lang
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 値写像の作用は合成の順に一致する。 -/
theorem comp_apply (f : a ⟶ b) (g : b ⟶ c) (s : a.lang.V.SortType) (x : a.data.carrier s) :
    (f ≫ g).w.onSort s x = g.w.onSort (f.lang.values.onSort s) (f.w.onSort s x) :=
  overComp_apply f.lang.values g.lang.values f.w g.w s x

end Base
end SHIGURE.Transport.Exact
