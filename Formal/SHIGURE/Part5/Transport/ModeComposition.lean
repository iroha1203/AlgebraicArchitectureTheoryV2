import Formal.SHIGURE.Part5.Transport.ModeRow

/-!
# 設定7.1　原始評価の恒等・合成

## Implementation notes

全体圏の射の合成は理論の引き戻しとその合成比較を使う。
第7章の係数を固定した行では単位・合成比較が関手の等式による同定なので、
両者の作用を担体の元で計算してから原始名の制限との交換を用いる。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} (D : Row r M)

/-- 単位の比較を評価すると、元の各値は同じである。 -/
theorem unit (X : TotalModel M) (s) (x : (D.data X).carrier s) :
    HEq ((D.state (𝟙 X)).onSort s x) x := by
  refine (D.state_apply _ _ _).trans ?_
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    CategoryTheory.Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app, eqToHom_map]
  exact eq_apply _ _ _

/-- 許可理論の射 f で引き戻した構造保存射は f の指定する sort の写像である。 -/
theorem pull {a b : J} (f : a ⟶ b) {A B : M.obj (op b)} (g : A ⟶ B)
    (s) (x : ((D.read a).obj ((M.map f.op).toFunctor.obj A)).carrier s) :
    HEq (((D.read a).map ((M.map f.op).toFunctor.map g)).onSort s x)
      (((D.read b).map g).onSort ((r.map f).lang.names.onSort s)
        ((eqToHom (D.reduct f A)).onSort s x)) := by
  have h := (eqToIso (D.square f)).hom.naturality g
  simp only [eqToIso.hom, eqToHom_app, CategoryTheory.Functor.comp_map] at h
  have he := congrArg (fun k => StructureMap.onSort k s x) h
  refine (eq_apply (D.reduct f B) s _).symm.trans (heq_of_eq (he.trans ?_))
  exact SignatureNames.restrictStructureMap_apply (r.map f).lang.names ((D.read b).map g) s _

/-- 任意の二つの射の合成を各担体上で計算する。 -/
theorem comp {X Y Z : TotalModel M} (f : X ⟶ Y) (g : Y ⟶ Z) (s)
    (x : (D.data X).carrier s) :
    HEq ((D.state (f ≫ g)).onSort s x)
      ((D.state g).onSort ((r.map f.base).lang.names.onSort s) ((D.state f).onSort s x)) := by
  refine (D.state_apply _ _ _).trans ?_
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    CategoryTheory.Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app,
    CategoryTheory.Functor.map_comp, eqToHom_map, Structure.comp_apply]
  exact (eq_apply _ _ _).trans ((D.pull f.base g.fiber s _).trans
    (D.state_apply g _ _).symm)

/-- 全体圏の射を指定テストで評価する。係数の固定は評価後に Reading で、元の担体では Row.Fixed で課す。 -/
def evaluation : Evaluation r (forget M) where
  read X := ⟨D.data X,D.holds X.base X.fiber⟩
  state := D.state
  unit := D.unit
  comp := D.comp

end SHIGURE.Transport.Exact.Row
