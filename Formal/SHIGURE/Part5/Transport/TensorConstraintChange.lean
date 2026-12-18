import Formal.SHIGURE.Part5.Transport.TensorClauseTerms
import Formal.SHIGURE.Part5.Transport.TensorConstraintLinear
import Formal.SHIGURE.Part5.Transport.TensorGraphChange

/-!
# 定理14.2　翻訳した式の再評価

## Implementation notes

式に含まれる交差と核に限って仮定を適用する。部分操作の原始グラフでは
拡大された実際の値写像を読み、像ではテンソル積の右完全性を使う。
得られたグラフの等式から、変更後にも各入力から値が一意に決まることを導く。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  {S T : Signature.{u}} {σ : S.SortType → T.SortType} {X : Space S T}
  (A : Diagrams k T) (h : ∀ p, Function.Injective ((A.dom p).subtype.baseChange R))

/-- 係数変更後に同じ翻訳先の原始宣言から式を再評価すると、元の解の像になる。 -/
theorem Constraint.eval_change (p : Constraint k σ X) (hc : p.Compatible R A) :
    ((p.eval A).baseChange R).map (X.extend R σ A h).toLinearMap =
      (p.change (algebraMap k R)).eval (extendTensorAt R A h) := by
  induction p with
  | rel r => exact change_submodule R A.carrier _ (A.rel r)
  | graph p => exact change_graph R A.carrier _ (A.dom p) (A.partialValue p) (h p)
  | @tensor X Y Z W p q hp hq =>
    rw [change, eval, eval, ← hp hc.1, ← hq hc.2]
    apply map_baseChange_bilinear
    intro x y
    exact Prod.ext (shapeBaseChange_tensor_tmul A.toTensorStructure X Z 1 x.1 y.1)
      (shapeBaseChange_tensor_tmul A.toTensorStructure Y W 1 x.2 y.2)
  | ker f => exact map_baseChange_ker _ _ _ _ (f.eval_change R A h) hc
  | both p q hp hq =>
    rw [eval, change, eval, map_baseChange_inf _ _ _ hc.2.2, hp hc.1, hq hc.2.1]
  | image f p ih =>
    rw [eval, change, eval, map_baseChange_map _ _ _ _ (f.eval_change R A h), ih hc]
  | preimage f p ih =>
    rw [eval, change, eval, map_baseChange_comap _ _ _ _ (f.eval_change R A h) _ hc.2, ih hc.1]

variable {i : SemanticChanges.TensorTheory.Substitution k S T} (d : Translation i)
  (hu : ∀ p, Function.Injective (project ((d.graph p).eval A)))
  (hm : ∀ p, Function.Injective ((d.domain A p).subtype.baseChange R))
  (hg : ∀ p, (d.graph p).Compatible R A)

include hu hm hg

/-- 係数変更した部分操作の値グラフは、翻訳先で再計算したグラフと一致する。 -/
theorem Translation.changed_graph (p : S.Partial) :
    let B := extendTensorAt R (d.reduct A hu) hm
    valueGraph (B.dom p) (B.partialValue p) =
      ((d.change (algebraMap k R)).graph p).eval (extendTensorAt R A h) := by
  have c := (d.graph p).eval_change R A h (hg p)
  rw [← d.reduct_graph A hu p] at c
  exact (change_graph R (A.carrier ∘ i.onSort) (S.partialArity p).inputs
    ((d.reduct A hu).dom p) ((d.reduct A hu).partialValue p) (hm p)).symm.trans c

/-- グラフの機能性は包含と式の条件から従い、変更後には仮定しない。 -/
theorem Translation.changed_unique (p : S.Partial) :
    Function.Injective (project (((d.change (algebraMap k R)).graph p).eval (extendTensorAt R A h))) := by
  rw [← d.changed_graph R A h hu hm hg p]
  exact project_injective _ _

end SHIGURE.Transport.TensorClause
