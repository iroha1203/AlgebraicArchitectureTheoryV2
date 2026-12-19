import Formal.SHIGURE.Part5.Transport.MarkedProtocolStateMap

/-!
# 構成14.10b　実行操作と観測の係数変更

## Implementation notes

実行圏上の各操作と観測を先に運び、両端の Law を別途輸送する。
回復した図式上の射との計算も各頂点で一致する。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v'} [Category.{w'} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D)

/-- 任意の操作と観測を運ぶ。 -/
def states (O : Paths V ⥤ C) : State O ⥤ State (O ⋙ F) where
  obj X := ⟨X.left ⋙q F.toPrefunctor,fun a => F.map (X.obs a)⟩
  map f := {
    app a := F.map (f.app a)
    naturality e :=
      (F.map_comp _ _).symm.trans ((congrArg F.map (f.naturality e)).trans (F.map_comp _ _))
    over a := (F.map_comp _ _).symm.trans (congrArg F.map (f.over a)) }
  map_id _ := State.Hom.ext (funext fun _ => F.map_id _)
  map_comp _ _ := State.Hom.ext (funext fun _ => F.map_comp _ _)

/-- 式 (2.14) の三族が保たれる。 -/
theorem lawful {A : State O} (h : A.Lawful) : ((states F O).obj A).Lawful where
  map_id a := (congrArg F.map (h.map_id a)).trans (F.map_id _)
  map_comp e g := (congrArg F.map (h.map_comp e g)).trans (F.map_comp _ _)
  naturality e :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (h.naturality e)).trans (F.map_comp _ _))

/-- 固定した観測対象とその上の図式に同じ関手を施す。 -/
def models {I : Type t} [Category.{z} I] (X : I ⥤ C) : Over X ⥤ Over (X ⋙ F) :=
  Over.post ((Functor.whiskeringRight _ _ _).obj F)

/-- 係数変更の前後で同じ射を得る。 -/
theorem realize_map {A B : State O} (ha : A.Lawful) (hb : B.Lawful) (f : A ⟶ B) :
    State.realize ((states F O).map f) (lawful F ha) (lawful F hb) =
      (models F O).map (State.realize f ha hb) := rfl

end SHIGURE.Transport.Execution.Marked.Change
