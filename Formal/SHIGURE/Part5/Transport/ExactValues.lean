import Formal.SHIGURE.Part5.Transport.ExactNative

/-!
# 構成14.4　実現から値の部分構造を取り出す

## Implementation notes

底に指定した値対象と実現でのその表示を同じ圏に置く。固定係数も含めた
値の演算と定数を表示間の同型で同定すると、座標を選び直した後も、同じ値写像と
可換な射を選べる。値の署名の制限には第1章の構造全体の一致を使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact

/-- 係数を固定する前の値の部分構造。 -/
structure Values (I : Type u) where
  /-- 元の宣言。 -/
  lang : Vocabulary I
  /-- 値の署名での構造。 -/
  data : Structure lang.V

namespace Values

variable {I : Type u} {a b c : Values I}

/-- 値の宣言に沿う射。 -/
structure Hom (a b : Values I) where
  /-- 名前の対応。 -/
  lang : Vocabulary.Hom a.lang b.lang
  /-- 値の演算と定数に対する保存式。 -/
  w : StructureMap a.data (lang.values.restrict b.data)

/-- 変わらない名前に沿う恒等写像。 -/
def identity (a : Values I) : Hom a a :=
  ⟨Vocabulary.identity a.lang, overId (StructureMap.id _)⟩

/-- 名前の対応に沿う値の写像の合成。 -/
def comp (f : Hom a b) (g : Hom b c) : Hom a c :=
  ⟨Vocabulary.comp f.lang g.lang, overComp f.lang.values g.lang.values f.w g.w⟩

/-- 原始名と値成分の一致。 -/
theorem Hom.ext {f g : Hom a b} (l : f.lang = g.lang)
    (h : ∀ s x, HEq (f.w.onSort s x) (g.w.onSort s x)) : f = g := by
  cases f
  cases g
  cases l
  congr 1
  exact StructureMap.ext fun s x => eq_of_heq (h s x)

/-- 値の表示の圏。 -/
instance : Category (Values I) where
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

/-- 宣言を取り出す。 -/
def vocabulary (I : Type u) : Values I ⥤ Vocabulary I where
  obj v := v.lang
  map f := f.lang
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 底に与えられた値写像をそのまま使う。 -/
def prescribed (K : I → Type u) : Base K ⥤ Values I where
  obj x := ⟨x.lang,x.data⟩
  map f := ⟨f.lang,f.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y Z : Native I}

/-- 値の署名への制限と名前対応が実現の構造全体で交換する。 -/
theorem square (f : X ⟶ Y) :
    X.lang.embed.val.restrict (f.lang.names.restrict Y.model.obj) =
      f.lang.values.restrict (Y.lang.embed.val.restrict Y.model.obj) := by
  rw [← SignatureNames.restrict_comp, f.lang.include_values, SignatureNames.restrict_comp]

/-- 値だけに制限した射。 -/
def restrict (f : X ⟶ Y) :
    StructureMap (X.lang.embed.val.restrict X.model.obj)
      (f.lang.values.restrict (Y.lang.embed.val.restrict Y.model.obj)) :=
  cast (congrArg₂ StructureMap (Eq.refl _) (square f))
    (X.lang.embed.val.restrictStructureMap f.state)

/-- 入出力の同定を除くと、値成分は元の射そのものである。 -/
theorem restrict_apply (f : X ⟶ Y) (s : X.lang.V.SortType)
    (x : X.model.obj.carrier (X.lang.embed.val.onSort s)) :
    HEq ((restrict f).onSort s x) (f.state.onSort (X.lang.embed.val.onSort s) x) := by
  unfold restrict
  rw [StructureMap.cast_onSort (Eq.refl _) (square f)]
  apply HEq.trans (cast_heq _ _)
  simp only [cast_eq, SignatureNames.restrictStructureMap_apply]
  rfl

/-- 型の同定を保つ値成分の作用。 -/
theorem apply_congr (g : Y ⟶ Z) {s t : Y.lang.P.signature.SortType} (st : s = t)
    {x : Y.model.obj.carrier s} {y : Y.model.obj.carrier t} (xy : HEq x y) :
    HEq (g.state.onSort s x) (g.state.onSort t y) := by
  cases st
  cases eq_of_heq xy
  rfl

/-- 実現を値の署名へ制限する関手。 -/
def read (I : Type u) : Native I ⥤ Values I where
  obj X := ⟨X.lang, X.lang.embed.val.restrict X.model.obj⟩
  map f := ⟨f.lang, restrict f⟩
  map_id X := by
    refine Hom.ext rfl ?_
    intro s x
    exact (restrict_apply (𝟙 X) s x).trans
      (heq_of_eq ((Native.id_apply X _ x).trans (overId_apply (StructureMap.id _) s x).symm))
  map_comp f g := by
    refine Hom.ext rfl ?_
    intro s x
    refine (restrict_apply (f ≫ g) s x).trans ?_
    rw [Native.comp_apply]
    refine HEq.trans ?_ (heq_of_eq (overComp_apply f.lang.values g.lang.values
      (restrict f) (restrict g) s x).symm)
    refine HEq.trans ?_ (restrict_apply g _ _).symm
    exact apply_congr g (congrArg (fun n => n.onSort s) f.lang.include_values)
      (restrict_apply f s x).symm

end Values
end SHIGURE.Transport.Exact
