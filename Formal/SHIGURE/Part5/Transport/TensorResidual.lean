import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics

/-!
# 定理14.2　テンソル式の環値残差

## Implementation notes

単位対象を終域とする二つの式の差を取る。入力側には任意のテンソル形を
許し、理論変更での位置の並べ替えと係数変更でのスカラーの像を別々に追う。
-/

universe u
noncomputable section
open scoped TensorProduct
namespace SHIGURE.Transport
open TensorRealization SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S T : Signature.{u}} {X : TensorShape S.SortType}

/-- 係数変更前の入力の像に対する、単位対象に値を取る式の評価。 -/
theorem tensor_scalar_eval (A : TensorStructure k S) (e : TensorExpression k S X .unit)
    (x : X.module A) :
    (e.mapScalars (algebraMap k R)).eval (extendStructure k R A)
      (shapeBaseChange A X ((1 : R) ⊗ₜ[k] x)) = algebraMap k R (e.eval A x) := by
  rw [eval_mapScalars_eq_extendShapeMap, extendShapeMap_unit, shapeBaseChange_unit]
  exact (Algebra.smul_def (show k from e.eval A x) (1 : R)).trans (mul_one _)

/-- 理論変更後の量は翻訳された式の量と同じ値を持つ。 -/
theorem tensor_translation_eval (i : SemanticChanges.TensorTheory.Substitution k S T) (A : TensorStructure k T)
    (e : TensorExpression k S X .unit) (x : X.module (structurePullback i A)) :
    e.eval (structurePullback i A) x = (i.expression e).eval A (shapeEquiv i A X x) :=
  LinearMap.congr_fun (eval_substitution i A e) x

/-- 翻訳後の式の差を係数変更し、元の入力の像で評価した環値残差。 -/
theorem tensor_residual (i : SemanticChanges.TensorTheory.Substitution k S T) (A : TensorStructure k T)
    (e d : TensorExpression k S X .unit) (x : X.module (structurePullback i A)) :
    let y := shapeBaseChange A (X.rename i.onSort) ((1 : R) ⊗ₜ[k] shapeEquiv i A X x)
    ((i.expression e).mapScalars (algebraMap k R)).eval (extendStructure k R A) y -
      ((i.expression d).mapScalars (algebraMap k R)).eval (extendStructure k R A) y =
      algebraMap k R (e.eval (structurePullback i A) x - d.eval (structurePullback i A) x) := by
  intro y
  have one (a : TensorExpression k S X .unit) :
      ((i.expression a).mapScalars (algebraMap k R)).eval (extendStructure k R A) y =
        algebraMap k R (a.eval (structurePullback i A) x) :=
    (tensor_scalar_eval (R := R) A (i.expression a) (shapeEquiv i A X x)).trans
      (congrArg (algebraMap k R) (tensor_translation_eval i A a x).symm)
  exact (congrArg₂ (fun a b : R => a - b) (one e) (one d)).trans
    (map_sub (algebraMap k R) _ _).symm

end SHIGURE.Transport
