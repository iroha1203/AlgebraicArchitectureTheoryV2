import Formal.SHIGURE.Part5.Transport.ModeCoordinates

/-!
# 構成14.4　テストに移る前の固定係数の担体

## Implementation notes

相対テストでの恒等性から元の層の射が恒等であるとは限らない。
理論ごとの指定担体を、名前変更による引き戻しと比較して全体圏で読む。
射の合成には第7章の単位比較と合成比較も入るので、これらが担体の
同定から得られる写像になることを関手の等式で確認する。
-/

open CategoryTheory Opposite
open SHIGURE.SemanticChanges
universe u v w j h c d
noncomputable section
namespace SHIGURE.Transport.Exact.Row

variable {J : Type j} [Category.{h} J] {M : Jᵒᵖ ⥤ Cat.{w,v}} {C : Type c} [Category.{d} C]

/-- 各理論のモデルの指定担体を、元の担体の圏に値を持つ関手で取り出す。 -/
structure Carrier (M : Jᵒᵖ ⥤ Cat.{w,v}) (C : Type c) [Category.{d} C] where
  /-- 理論ごとの担体とその射。 -/
  read (a : J) : M.obj (op a) ⥤ C
  /-- 係数 sort の名前の保存。 -/
  square {a b : J} (f : a ⟶ b) : (M.map f.op).toFunctor ⋙ read a = read b

namespace Carrier

variable (G : Carrier M C) {a b : J}

/-- 係数 sort の原始対応に関する同定。 -/
theorem same (f : a ⟶ b) (Y : M.obj (op b)) :
    (G.read a).obj ((M.map f.op).toFunctor.obj Y) = (G.read b).obj Y :=
  Functor.congr_obj (G.square f) Y

/-- 全体圏での担体写像。 -/
def action {X Y : TotalModel M} (f : X ⟶ Y) :
    (G.read X.base).obj X.fiber ⟶ (G.read Y.base).obj Y.fiber :=
  (G.read X.base).map f.fiber ≫ eqToHom (G.same f.base Y.fiber)

/-- 名前変更後の射の担体成分を同定する。 -/
theorem pull (f : a ⟶ b) {A B : M.obj (op b)} (g : A ⟶ B) :
    (G.read a).map ((M.map f.op).toFunctor.map g) ≫ eqToHom (G.same f B) =
      eqToHom (G.same f A) ≫ (G.read b).map g := by
  simpa only [eqToHom_app, CategoryTheory.Functor.comp_map] using (eqToHom (G.square f)).naturality g

/-- 全ての許可された理論変更に沿って担体を読む。 -/
def total : TotalModel M ⥤ C where
  obj X := (G.read X.base).obj X.fiber
  map f := G.action f
  map_id X := by
    simp only [action,Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
      CategoryTheory.Functor.toPseudoFunctor'_mapId,eqToIso.inv,Cat.eqToHom_app,
      eqToHom_map,eqToHom_trans,eqToHom_refl]
  map_comp f g := by
    simp only [action,Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      CategoryTheory.Functor.toPseudoFunctor'_mapComp,eqToIso.inv,Cat.eqToHom_app,
      CategoryTheory.Functor.map_comp,eqToHom_map,Category.assoc,eqToHom_trans]
    rw [← Category.assoc (eqToHom (G.same f.base _)), ← G.pull f.base g.fiber,
      Category.assoc,eqToHom_trans]
    rfl

/-- 固定担体での標準の引き戻しは同定だけである。 -/
theorem cartesian (e : a ≅ b) (Y : M.obj (op b)) :
    G.total.map (totalCartesianIso M.toPseudoFunctor' e Y).hom = eqToHom (G.same e.hom Y) := by
  change (G.read a).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

end Carrier
end SHIGURE.Transport.Exact.Row
