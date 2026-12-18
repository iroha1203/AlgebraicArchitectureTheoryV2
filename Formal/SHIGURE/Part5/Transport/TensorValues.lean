import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics
import Formal.SHIGURE.Part2.Tensor.UniversalTerms

/-!
# 定理14.2　原始量を含む sort 値の式からのスカラー読み取り

## Implementation notes

原始量の出力型はテンソル単位とは異なる。出力加群から係数環への線形写像を
係数拡大した後に第4章のスカラー比較を施す。特に出力が係数環である場合は
恒等写像で読める。テンソル式にも、変数の反復や束縛を許す項にも適用する。
-/

universe u
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace SHIGURE.Transport
open TensorRealization SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S T : Signature.{u}} {X : TensorShape S.SortType} {s : S.SortType}
  {M : Type u} [AddCommGroup M] [Module k M]

/-- 出力を読み取る線形写像の係数拡大。 -/
def tensorScalar (R : Type u) [CommRing R] [Algebra k R] (v : M →ₗ[k] k) :
    R ⊗[k] M →ₗ[R] R :=
  (extendScalarSort R).toLinearMap.comp (v.baseChange R)

/-- 係数環に値を取る写像の拡大は、元の値に環射を施す。 -/
theorem tensorScalar_unit (v : M →ₗ[k] k) (x : M) :
    tensorScalar R v ((1 : R) ⊗ₜ[k] x) = algebraMap k R (v x) := by
  rw [tensorScalar, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    extendScalarSort_tmul, Algebra.smul_def, mul_one]

variable (i : SemanticChanges.TensorTheory.Substitution k S T) (A : TensorStructure k T)

/-- 操作と量を含む式の翻訳を対象の出力 sort で計算する。 -/
theorem tensor_sort_eval (e : TensorExpression k S X (.sort s))
    (x : X.module (structurePullback i A)) :
    ((i.expression e).mapScalars (algebraMap k R)).eval (extendStructure k R A)
      (shapeBaseChange A (X.rename i.onSort) ((1 : R) ⊗ₜ[k] shapeEquiv i A X x)) =
        (1 : R) ⊗ₜ[k] e.eval (structurePullback i A) x := by
  rw [eval_mapScalars_eq_extendShapeMap, extendShapeMap_unit]
  have h : e.eval (structurePullback i A) x =
      (i.expression e).eval A (shapeEquiv i A X x) :=
    LinearMap.congr_fun (eval_substitution i A e) x
  exact congrArg (fun z : A.carrier (i.onSort s) => (1 : R) ⊗ₜ[k] z) h.symm

/-- スカラーを観測する任意の指定量について第14章の残差の式を得る。 -/
theorem tensor_sort_residual (e d : TensorExpression k S X (.sort s))
    (v : A.carrier (i.onSort s) →ₗ[k] k) (x : X.module (structurePullback i A)) :
    let y := shapeBaseChange A (X.rename i.onSort) ((1 : R) ⊗ₜ[k] shapeEquiv i A X x)
    tensorScalar R v (((i.expression e).mapScalars (algebraMap k R)).eval (extendStructure k R A) y) -
      tensorScalar R v (((i.expression d).mapScalars (algebraMap k R)).eval (extendStructure k R A) y) =
      algebraMap k R (v (e.eval (structurePullback i A) x) - v (d.eval (structurePullback i A) x)) := by
  intro y
  have h (t : TensorExpression k S X (.sort s)) :=
    (congrArg (tensorScalar R v) (tensor_sort_eval (R := R) i A t x)).trans (tensorScalar_unit v _)
  exact (congrArg₂ (fun a b : R => a - b) (h e) (h d)).trans (map_sub (algebraMap k R) _ _).symm

/-- 原始量そのものを翻訳して入力テンソル上で係数変更する。 -/
theorem tensor_quantity_scalar (q : S.Quantity)
    (v : A.carrier (i.onSort (S.quantityArity q).output) →ₗ[k] k)
    (x : ∀ j : TensorPosition (S.quantityArity q).inputs, A.carrier (i.onSort j.1)) :
    tensorScalar R v (((i.expression (.quantity q)).mapScalars (algebraMap k R)).eval
      (extendStructure k R A)
      (shapeBaseChange A _ ((1 : R) ⊗ₜ[k] shapeEquiv i A (.arguments (S.quantityArity q).inputs)
        (PiTensorProduct.tprod k x)))) =
      algebraMap k R (v ((structurePullback i A).quantity q x)) := by
  refine (congrArg (tensorScalar R v)
    (tensor_sort_eval (R := R) i A (.quantity q) (PiTensorProduct.tprod k x))).trans ?_
  rw [tensorScalar_unit]
  exact congrArg (fun a => algebraMap k R (v a))
    (PiTensorProduct.lift.tprod (φ := (structurePullback i A).quantity q) x)

/-- 命題4.10の束縛を含む項の差でも、任意の係数代数で同じ読み取りを使える。 -/
theorem tensor_term_residual {Γ : List S.SortType} (e d : TensorTerm S Γ s)
    (v : A.carrier (i.onSort s) →ₗ[k] k)
    (x : ∀ j : TensorPosition Γ, A.carrier (i.onSort j.1)) :
    let D := structurePullback i A
    let y := fun j : TensorPosition Γ => (1 : R) ⊗ₜ[k] x j
    tensorScalar R v (e.eval (extendStructure k R D) y) -
      tensorScalar R v (d.eval (extendStructure k R D) y) =
      algebraMap k R (v (e.eval D x) - v (d.eval D x)) := by
  intro D y
  have h (t : TensorTerm S Γ s) :=
    (congrArg (tensorScalar R v) (TensorTerm.eval_unit (R := R) D x t)).trans (tensorScalar_unit v _)
  exact (congrArg₂ (fun a b : R => a - b) (h e) (h d)).trans (map_sub (algebraMap k R) _ _).symm

end SHIGURE.Transport
