import Mathlib.CategoryTheory.Whiskering
import Formal.SHIGURE.Part1.ProtocolGenerated

/-!
# 例14.7　実行圏への包含に沿う制限

## Implementation notes

第2章の protocol は固定した観測図式の上の圏である。
経路に関係を課す場合も扱えるように、まず実行圏の関手で制限する。
自由な場合は選んだ生成辺の写像から経路の関手を作る。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Execution

variable {D C : Type u} [Category.{u} D] [Category.{u} C]
  (i : D ⥤ C) (O : C ⥤ Type u)

/-- 状態図式と観測を同時に制限する。 -/
def restriction : Protocol O ⥤ Protocol (i ⋙ O) :=
  Over.post ((Functor.whiskeringLeft D C (Type u)).obj i)

/-- 制限後の状態は選んだ頂点の状態である。 -/
theorem state (P : Protocol O) (x : D) :
    ((restriction i O).obj P).left.obj x = P.left.obj (i.obj x) := rfl

/-- 制限後の実行は元の経路の実行。 -/
theorem run (P : Protocol O) {x y : D} (p : x ⟶ y) :
    ((restriction i O).obj P).left.map p = P.left.map (i.map p) := rfl

/-- 観測は同じ頂点で比較する。 -/
theorem observe (P : Protocol O) (x : D) :
    ((restriction i O).obj P).hom.app x = P.hom.app (i.obj x) := rfl

/-- 射は保持した頂点の成分に制限する。 -/
theorem map {P Q : Protocol O} (f : P ⟶ Q) (x : D) :
    ((restriction i O).map f).left.app x = f.left.app (i.obj x) := rfl

variable {U V : Type u} [Quiver.{u} U] [Quiver.{u} V] (j : U ⥤q V)

/-- 生成グラフの包含から経路の関手を得る。 -/
def paths : Paths U ⥤ Paths V := Paths.lift (j ⋙q Paths.of V)

/-- 新しい生成辺を元の一辺の経路として読む。 -/
theorem paths_edge {a b : U} (e : a ⟶ b) :
    (paths j).map ((Paths.of U).map e) = (Paths.of V).map (j.map e) := rfl

/-- 自由実行圏では保持された各辺でまさに元の実行が得られる。 -/
theorem restriction_edge (A : Paths V ⥤ Type u) (P : Protocol A) {a b : U} (e : a ⟶ b) :
    ((restriction (paths j) A).obj P).left.map ((Paths.of U).map e) =
      P.left.map ((Paths.of V).map (j.map e)) := by
  rw [run,paths_edge]

end SHIGURE.Transport.Execution
