import Formal.SHIGURE.Part5.Transport.ExactFiber
import Formal.SHIGURE.Part5.Transport.ExactLift
import Formal.SHIGURE.Part5.Transport.ExactReindex
import Formal.SHIGURE.Part5.Transport.ExactCoordinate

/-!
# 構成14.4・定理14.5　標準表示と座標を選び直した表示

## Implementation notes

原始名を読み替えた後の実現に座標を指定する。値の同定はその座標の逆と
底の値写像から計算するので、座標を変えたときも固定係数の元は同じである。
対象の底に関する等式を最初に吸収し、第3部の厳密なファイバーの共役関手を使う。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I : Type u} {C : Type v} [Category.{w} C]
  {K : I → Type u} {R : Display I C} {a b : Base K}

/-- 名前対応上で実現方式の担体を移すための選択。値写像と Atom はまだ移していない。 -/
structure Choice (X : Total K R) (e : X.base ≅ b) where
  /-- 名前と座標を変更した実現。 -/
  obj : C
  /-- 指定する座標の同型。 -/
  iso : X.obj ≅ obj
  /-- 対応先と同じ名前を用いる。 -/
  same : (R.values.obj obj).lang = b.lang
  /-- 座標の同型は与えられた名前対応上にある。 -/
  over : (Values.vocabulary I).map (R.values.map iso.hom) ≫ eqToHom same =
    (Values.vocabulary I).map X.frame.hom ≫ (Base.vocabulary K).map e.hom

namespace Choice

variable {X : Total K R} {e : X.base ≅ b} (t : Choice X e)

/-- 指定した座標で、値と Atom を含む実現を計算する。 -/
def target (t : Choice X e) := Total.move e t.iso t.same t.over

/-- 定理14.5 の標準射を含む全体圏の同型。 -/
def lift (t : Choice X e) : X ≅ t.target := Total.standard e t.iso t.same t.over

/-- 任意の後続の底射に対する一意的な因子分解。 -/
theorem bijective (Z : Total K R) (v : b ⟶ Z.base) :
    Function.Bijective (Ariadne.precompLift (Total.projection K R) t.lift.hom (Z := Z) v) :=
  Total.bijective e t.iso t.same t.over Z v

/-- 指定を加えた射影についての強い opcartesian 性。 -/
theorem strong : Ariadne.Strong (Total.projection K R) t.lift.hom :=
  Total.strong e t.iso t.same t.over

end Choice

/-- ファイバー上での選択に使う、実際の対象の底から出る同型。 -/
def atBase (e : a ≅ b) (X : (Total.projection K R).Fiber a) : X.val.base ≅ b :=
  eqToIso X.property ≪≫ e

/-- 構成14.4 の対象別の座標を射の共役に渡す。 -/
def lifts (e : a ≅ b)
    (t : ∀ X : (Total.projection K R).Fiber a, Choice X.val (atBase e X)) :
    FiberLift (Total.projection K R) e where
  obj X := ⟨(t X).target,rfl⟩
  iso X := (t X).lift
  over X := by
    apply IsHomLift.of_fac' (Total.projection K R) _ _ X.property rfl
    rw [eqToHom_refl, Category.comp_id]
    rfl

namespace Native

variable (X : Total K (native I)) (e : X.base ≅ b)

/-- 値の同定の名前成分を通じて指定された原始名の同型。 -/
def names : X.obj.lang ≅ b.lang :=
  (Values.vocabulary I).mapIso X.frame ≪≫ (Base.vocabulary K).mapIso e

/-- 逆の名前で原始演算、関係、部分定義域、量、全必須 Law を読む標準表示。 -/
def canonical : Choice X e where
  obj := reindex (names X e)
  iso := reindexIso (names X e)
  same := rfl
  over := by rw [eqToHom_refl, Category.comp_id]; rfl

/-- 各 sort の担体と同型を指定して原始構造を共役する表示。 -/
def coordinates (Y : b.lang.P.signature.SortType → Type u)
    (t : ∀ s, (canonical X e).obj.model.obj.carrier s ≃ Y s) : Choice X e where
  obj := change (canonical X e).obj Y t
  iso := (canonical X e).iso ≪≫ changeIso (canonical X e).obj Y t
  same := rfl
  over := by rw [eqToHom_refl, Category.comp_id]; rfl

/-- 標準表示は指定された値対象への写像を適用しつつ名前だけを変える。 -/
def standardLifts (e : a ≅ b) : FiberLift (Total.projection K (native I)) e :=
  lifts e fun X => canonical X.val (atBase e X)

/-- 定理14.5 の順逆関手と随伴同値。 -/
def transport (e : a ≅ b) :
    (Total.projection K (native I)).Fiber a ≌ (Total.projection K (native I)).Fiber b :=
  (standardLifts e).equivalence (standardLifts e.symm)

end Native
end SHIGURE.Transport.Exact
