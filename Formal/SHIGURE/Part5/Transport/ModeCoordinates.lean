import Formal.SHIGURE.Part5.Transport.ModeTransport

/-!
# 構成14.4　標準再添字づけの後の座標変更

## Implementation notes

理論を固定したモデル圏の同型を第7章の全体圏に入れる。
このとき挿入される単位比較が係数の各元を保つことを示してから、
原始事実と値の指定を運ぶ。方式別に原始構造を共役したときに使う。
-/

open CategoryTheory Opposite
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M) {a b : J}

/-- 理論を固定したときに実現の射を評価する。 -/
theorem vertical_apply {A B : M.obj (op b)} (g : A ⟶ B) (s)
    (x : ((D.read b).obj A).carrier s) :
    HEq ((D.state ((Pseudofunctor.CoGrothendieck.ι M.toPseudoFunctor' b).map g)).onSort s x)
      (((D.read b).map g).onSort s x) := by
  refine (D.state_apply _ _ _).trans ?_
  simp only [Pseudofunctor.CoGrothendieck.ι,
    CategoryTheory.Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app,
    CategoryTheory.Functor.map_comp, eqToHom_map, Structure.comp_apply]
  exact eq_apply _ _ _

/-- 固定係数の担体と各元を保つ実現の同型。 -/
structure Coordinates (b : J) (A : M.obj (op b)) where
  /-- 新たな担体と移した原始構造を備えた実現。 -/
  obj : M.obj (op b)
  /-- 新旧の実現の構造保存同型。 -/
  iso : A ≅ obj
  /-- 固定係数では座標を変えない。 -/
  fixed (i : I) :
    let s := (r.obj b).lang.embed.val.onSort ((r.obj b).lang.coeff i)
    ((D.read b).obj A).carrier s = ((D.read b).obj obj).carrier s ∧
    ∀ x, HEq (((D.read b).map iso.hom).onSort s x) x

/-- 恒等同型は座標を変えない。 -/
def unchanged (A : M.obj (op b)) : D.Coordinates b A where
  obj := A
  iso := Iso.refl _
  fixed i := by
    refine ⟨rfl,fun x => ?_⟩
    rw [Iso.refl_hom,CategoryTheory.Functor.map_id]
    rfl

/-- 実現の同型を全体圏に入れても係数の担体と各元は固定される。 -/
theorem vertical_fixed {A : M.obj (op b)} (c : D.Coordinates b A) :
    Values.Fixes (D.evaluation.display.values.map
      ((Pseudofunctor.CoGrothendieck.ι M.toPseudoFunctor' b).map c.iso.hom)) := by
  apply (Values.fixes_read _).mpr
  exact fun i => ⟨(c.fixed i).1,fun x =>
    (D.vertical_apply c.iso.hom _ x).trans ((c.fixed i).2 x)⟩

/-- 理論変更の後で実現の座標を取り替え、指定付き対象の持ち上げに渡す。 -/
def coordinates (X : D.Object) (e : X.data.obj.base ≅ b)
    (c : D.Coordinates b (D.canonical X e).obj.fiber) : Evaluation.Change X e where
  obj := ⟨b,c.obj⟩
  iso := (D.canonical X e).iso ≪≫
    (Pseudofunctor.CoGrothendieck.ι M.toPseudoFunctor' b).mapIso c.iso
  dest := rfl
  base := by
    rw [Iso.trans_hom,CategoryTheory.Functor.map_comp,eqToHom_refl,Category.comp_id]
    exact (Category.comp_id _).trans (SemanticChanges.totalCartesianIso_inv_base _ _ _)
  fixed := by
    rw [Iso.trans_hom, CategoryTheory.Functor.map_comp]
    exact (D.canonical X e).fixed.comp (D.vertical_fixed c)

/-- 各対象ごとに座標を取り直して得る射の共役と強い持ち上げ。 -/
def chosen (e : a ≅ b) (c : ∀ X : D.projection.Fiber a,
    D.Coordinates b (D.canonical X.val (D.atSource e X)).obj.fiber) : FiberLift D.projection e :=
  D.family e fun X => D.coordinates X.val (D.atSource e X) (c X)

end SHIGURE.Transport.Exact.Row
