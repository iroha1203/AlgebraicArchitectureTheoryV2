import Formal.SHIGURE.Part5.Transport.ExactFixed
import Formal.SHIGURE.Part5.Transport.ExactAtom

/-!
# 構成14.4　値と Atom を指定した全体圏

## Implementation notes

値の部分構造と Atom を取り出す関手がある圏への共通構成を与える。
Law の確認はこの入力を作る側で行う。集合値の実現では Native の各対象に
全必須 Law の証明があり、native がその実現の構造と評価を使う。
値の表示と指定値の同定を名前を変えない同型で与え、任意の表示で
観測の可換性を課す。指定された事実には重複のない添字を用いる。
外部の報告はこの添字への写像として別に保持できる。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I : Type u} {C : Type v} [Category.{w} C]

/-- 事実の付いた宣言の、原始名に沿う像。 -/
def declaration {a b : Vocabulary I} (f : a ⟶ b) : Declaration a.P → Declaration b.P :=
  Declaration.renameNames f.names f.laws

/-- 二段の名前対応による宣言の像。 -/
theorem declaration_comp {a b c : Vocabulary I} (f : a ⟶ b) (g : b ⟶ c) (d : Declaration a.P) :
    declaration (f ≫ g) d = declaration g (declaration f d) :=
  Vocabulary.rename_comp f g d

/-- 実現方式から取り出す値の構造と Atom。 -/
structure Display (I : Type u) (C : Type v) [Category.{w} C] where
  /-- 値の部分構造を取る関手。 -/
  values : C ⥤ Values I
  /-- すべての評価事実を取る関手。 -/
  facts : C ⥤ Type u
  /-- 各事実の宣言。 -/
  label (A : C) : facts.obj A → Declaration (values.obj A).lang.P
  /-- 事実を送ると対応する宣言に移る。 -/
  natural {A B : C} (f : A ⟶ B) (x : facts.obj A) :
    label B (facts.map f x) = declaration (values.map f).lang (label A x)

/-- 第1章の六種類の評価事実を読む場合。 -/
def native (I : Type u) : Display I (Native I) where
  values := Values.read I
  facts := Native.facts I
  label X := Declaration.ofFact (P := X.lang.P)
  natural f x := Native.facts_label f x

/-- 底、その上の実現、指定値と指定事実。 -/
structure Total (K : I → Type u) (R : Display I C) where
  /-- 底の宣言と値。 -/
  base : Base K
  /-- 指定を加える前の圏の対象。 -/
  obj : C
  /-- 実現の値の表示と指定値の同定。 -/
  frame : R.values.obj obj ≅ (Values.prescribed K).obj base
  /-- 実現の宣言は指定した底の宣言である。 -/
  same : (R.values.obj obj).lang = base.lang
  /-- 同定は名前を変えない。 -/
  fixed : frame.hom.lang = eqToHom same
  /-- 実現自体の係数担体も指定のものと一致し、同定は全ての元を固定する。 -/
  scalar : Values.Fixes frame.hom
  /-- 報告元を忘れた後の観測事実。 -/
  atom : base.lang.Index ↪ R.facts.obj obj
  /-- 事実を指定した宣言で読む。 -/
  labelled (j : base.lang.Index) :
    declaration frame.hom.lang (R.label obj (atom j)) = base.lang.label j

namespace Total

variable {K : I → Type u} {R : Display I C} {X Y Z : Total K R}

/-- 底射と、値の可換式・指定 Atom の入力と値を保つ実現の射。 -/
structure Hom (X Y : Total K R) where
  /-- 底射。 -/
  base : X.base ⟶ Y.base
  /-- 指定を加える前の圏の射。 -/
  map : X.obj ⟶ Y.obj
  /-- 宣言および全ての値対象についての可換式。 -/
  square : R.values.map map ≫ Y.frame.hom = X.frame.hom ≫ (Values.prescribed K).map base
  /-- 全ての指定事実での可換式。 -/
  facts (j : X.base.lang.Index) : R.facts.map map (X.atom j) = Y.atom (base.lang.index j)

/-- 観測事実を固定する恒等射。 -/
def identity (X : Total K R) : Hom X X where
  base := 𝟙 _
  map := 𝟙 _
  square := by simp
  facts j := by rw [R.facts.map_id]; rfl

/-- 二つの可換式を順に貼り合わせる。 -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  base := f.base ≫ g.base
  map := f.map ≫ g.map
  square := by
    rw [Functor.map_comp, Category.assoc, g.square, ← Category.assoc, f.square,
      Category.assoc, Functor.map_comp]
  facts j := by
    rw [Functor.map_comp, types_comp_apply, f.facts, g.facts]
    rfl

/-- 底射と実現の射だけで射が決まる。 -/
@[ext] theorem Hom.ext {f g : Hom X Y} (base : f.base = g.base) (map : f.map = g.map) :
    f = g := by cases f; cases g; congr

/-- 構成14.4 の全体圏。 -/
instance : Category (Total K R) where
  Hom := Hom
  id := identity
  comp := comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- 構成14.4 の射影関手。 -/
def projection (K : I → Type u) (R : Display I C) : Total K R ⥤ Base K where
  obj X := X.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 表示を忘れても全体圏の各射は実現の係数担体で恒等となる。 -/
theorem map_fixes (f : X ⟶ Y) : Values.Fixes (R.values.map f.map) := by
  have h := (X.scalar.comp (Values.fixes_prescribed f.base)).comp
    (Values.Fixes.inv Y.frame Y.scalar)
  rw [← f.square, Category.assoc, Y.frame.hom_inv_id, Category.comp_id] at h
  exact h

/-- 各実現の固定係数 sort の担体は指定された型である。 -/
theorem scalar_eq (X : Total K R) (j : I) :
    (R.values.obj X.obj).scalars j = K j :=
  (X.scalar j).1.trans (X.base.fixed j)

/-- 指定を忘れた実現の射。 -/
def underlying (K : I → Type u) (R : Display I C) : Total K R ⥤ C where
  obj X := X.obj
  map f := f.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 任意の報告元から観測事実を取り出す。同じ事実の報告を重ねてよい。 -/
def reports (X : Total K R) {J : Type*} (r : J → X.base.lang.Index) : J → R.facts.obj X.obj :=
  X.atom ∘ r

/-- 全ての添字を報告すれば、重複を除いた事実の集合は変わらない。 -/
theorem reports_range (X : Total K R) {J : Type*} (r : J → X.base.lang.Index)
    (h : Function.Surjective r) : Set.range (X.reports r) = Set.range X.atom := by
  rw [reports, Set.range_comp, h.range_eq, Set.image_univ]

end Total
end SHIGURE.Transport.Exact
