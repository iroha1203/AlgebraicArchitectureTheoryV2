import Formal.SHIGURE.Part5.Transport.ProtocolBaseSolutions
import Formal.SHIGURE.Part5.Transport.MarkedProtocolEndpoint

/-!
# 構成14.10b　辺を忘れる操作と係数変更の交換

## Implementation notes

二つの順で生記録、全ての比較、規則のパラメータと観測値を運ぶ。
全ての操作を残る頂点または経路で計算できるので、等式として一致する。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

variable {U : Type u} [Quiver.{u} U] (j : U ⥤q V)

/-- 観測付き図式上の交換式。 -/
theorem model_square (O : Paths V ⥤ C) :
    select j O ⋙ models F (paths j ⋙ O) = models F O ⋙ select j (O ⋙ F) := rfl

/-- 生の状態とその全ての射における交換式。 -/
theorem state_square (O : Paths V ⥤ C) :
    State.pull (paths j) O ⋙ states F (paths j ⋙ O) =
      states F O ⋙ State.pull (paths j) (O ⋙ F) := rfl

/-- 印と両端の構造同型を含む一節の交換式。 -/
theorem one_square (O : Paths V ⥤ C) :
    steps j O P ⋙ one F η (paths j ⋙ O) = one F η O ⋙ steps j (O ⋙ F) Q := rfl

/-- 全ての節の記録とその全比較における交換式。 -/
theorem raw_square (O : Paths V ⥤ C) :
    restrict j O P ⋙ raw F η (paths j ⋙ O) = raw F η O ⋙ restrict j (O ⋙ F) Q := by
  exact (Tree.map_comp (steps j O P) (one F η (paths j ⋙ O))).trans
    (Tree.map_comp (one F η O) (steps j (O ⋙ F) Q)).symm

/-- 恒等規則のパラメータの交換式。合成のパラメータは単元。 -/
theorem initial_square (s : Start O P) :
    initial F η (start j s) = start j (initial F η s) := rfl

variable (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 残る位置の係数変更後の値条件。 -/
def regions (j : U ⥤q V) (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val)))) :
    ∀ i : (d.keep j).J, Set (Q.obj (F.obj ((paths j ⋙ O).obj i.val))) :=
  fun i => r ⟨_,i.property⟩

include hr in
/-- 部分関手の条件を残る各位置で使える。 -/
theorem regions_map : ∀ i : (d.keep j).J, Set.MapsTo (η.app ((paths j ⋙ O).obj i.val))
    ((d.keep j).region i) (regions F j d r i) :=
  fun i => hr ⟨_,i.property⟩

/-- どちらの順でも、残す観測に係数変更を施す。 -/
theorem values_square (x : d.Values) :
    values F η (d.keep j) (regions F j d r) (d.project j x) =
      (target F Q d r).project j (values F η d r x) := rfl

end SHIGURE.Transport.Execution.Marked.Change
