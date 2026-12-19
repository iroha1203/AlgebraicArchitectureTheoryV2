import Formal.SHIGURE.Part5.Transport.MarkedProtocolTreeMap

/-!
# 構成14.10b　比較を含む生記録の制限

## Implementation notes

両端の図式の同型の制限を各節に用いる。印を運ぶ式と状態写像の
正方形は残した頂点で元の条件を用いる。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {O : Paths V ⥤ C} {P : C ⥤ Type m}
variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 各節での制限。 -/
def steps (O : Paths V ⥤ C) (P : C ⥤ Type m) : Step O P ⥤ Step (paths j ⋙ O) P where
  obj := Step.keep j
  map f := {
    left := (State.pull (paths j) O).mapIso f.left
    right := (State.pull (paths j) O).mapIso f.right
    square a := f.square ((paths j).obj a)
    points a := f.points ((paths j).obj a) }
  map_id _ := Step.Comparison.ext (Iso.ext ((State.pull (paths j) O).map_id _))
    (Iso.ext ((State.pull (paths j) O).map_id _))
  map_comp _ _ := Step.Comparison.ext (Iso.ext ((State.pull (paths j) O).map_comp _ _))
    (Iso.ext ((State.pull (paths j) O).map_comp _ _))

/-- 証人の木を含む全ての生記録に作用する制限関手。 -/
def restrict (O : Paths V ⥤ C) (P : C ⥤ Type m) : Raw O P ⥤ Raw (paths j ⋙ O) P :=
  Tree.map (steps j O P)

/-- 許容条件を直接、主要成分の式で定める。 -/
def allowed (x : Raw O P) := x.main.Valid

/-- 全ての生記録に適用できる許容条件の保存。 -/
theorem allowed_restrict {x : Raw O P} (h : allowed x) :
    allowed ((restrict j O P).obj x) :=
  x.main.valid_keep j h

/-- 主成分の比較の制限を、任意の木の上で計算する。 -/
theorem restrict_main {x y : Raw O P} (f : x ⟶ y) :
    Tree.top ((restrict j O P).map f) = (steps j O P).map (Tree.top f) :=
  Tree.map_top _ _

end SHIGURE.Transport.Execution.Marked
