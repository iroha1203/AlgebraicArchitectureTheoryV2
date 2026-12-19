import Formal.SHIGURE.Part5.Transport.CompleteAtoms

/-!
# 系14.10a　各原始読み取りの値写像

## Implementation notes

許可理論上での実現の変換を評価し、型の表示の等式を介して観測を読む。
名前と状態の写像および値の写像は解族を作る原始対応の成分である。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k n h g
noncomputable section
namespace SHIGURE.Transport.Solution.Complete

variable {I : Type i} {K : I → Type i} {J : Type k} [Category.{n} J]
    {r : J ⥤ Exact.Base K} {M : Jᵒᵖ ⥤ Cat.{h,g}} (D : Exact.Row r M)
    {b b' : J}
variable (e : b ≅ b')
    (c : ∀ X : D.projection.Fiber b,
      Exact.Evaluation.Change (D := D.evaluation) X.val (D.atSource e X))
    (X : D.projection.Fiber b)

namespace Atom

/-- 各 sort の成分は実現に作用する同じ構造写像である。 -/
theorem state_apply (s : (D.evaluation.functor.obj X.val.data.obj).lang.P.signature.SortType)
    (x : (D.evaluation.read X.val.data.obj).obj.carrier s) :
    map D e c (.state X s) x = (D.evaluation.functor.map (c X).iso.hom).state.onSort s x := rfl

/-- 各量に対する構成14.4 の観測の交換式。右辺は記録の指定値に作用する
同じ原始型の写像。入力は左辺で全成分に状態写像を適用する。 -/
theorem observe (q : (D.evaluation.functor.obj X.val.data.obj).lang.P.signature.Quantity)
    (x : Assignment (D.evaluation.read X.val.data.obj).obj.carrier
        ((D.evaluation.functor.obj X.val.data.obj).lang.P.signature.quantityArity q).inputs) :
    let f := (c X).standard.hom
    let m := r.map ((Exact.Row.forget M).map f.arrow.map)
    Exact.Native.observe (D.evaluation.observe.obj (c X).target) (m.lang.names.onQuantity q)
      (Exact.Native.mapInputs (D.evaluation.functor.map f.arrow.map) x
        (congrArg Arity.inputs (m.lang.names.quantityArity q))) =
    map D e c .point (Exact.Base.point (eqToHom (congrArg r.obj X.property))
      (Exact.Base.point (eqToHom X.val.prescribed)
        (Exact.Native.observe (D.evaluation.observe.obj X.val) q x))) := by
  refine (D.evaluation.observe_map (c X).standard.hom q x).trans ?_
  change Exact.Base.point (eqToHom X.val.prescribed ≫
    r.map (eqToHom X.property ≫ e.hom)) _ = _
  rw [r.map_comp,eqToHom_map,Exact.Base.point_comp,Exact.Base.point_comp]
  rfl

end Atom
end SHIGURE.Transport.Solution.Complete
