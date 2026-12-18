import Formal.SHIGURE.Part5.Transport.ModeSquare
import Formal.SHIGURE.Part5.Transport.TensorObservation

/-!
# 構成14.4・定理14.5　テンソル方式の原始名による制限

## Implementation notes

第7章のテンソル Law モデルを `tensorRead` で評価し、`Row.square` に必要な
関手等式を示す。全域操作と量の入力は第4章のテンソルの位置と第1章の変数の
対応で比較する。対象の一致だけでは実現の射を輸送できないため、各 sort で
モデル射の線形写像も比較する。後続の底射にも使えるよう、名前対応は任意とする。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.TensorTest
open TensorRealization SemanticChanges SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k]

/-- 構成14.4 の入力の再添字づけ。arity の同定後、テンソルの各位置には
第1章の代入を名前で移したものと同じ元が入る。 -/
private theorem arguments {I J : Type u} (f : I → J) (M : J → ModuleCat.{u} k)
    {a : Arity I} {b : Arity J} (e : ⟨a.inputs.map f, f a.output⟩ = b)
    (xs : Assignment (fun s => (M (f s) : Type u)) a.inputs) :
    reindexedTensorArguments f M e (fun i => xs.get i.2) =
      fun i => (show Assignment (fun t => (M t : Type u)) b.inputs from
        congrArg Arity.inputs e ▸ xs.mapSorts f).get i.2 := by
  subst b
  exact RealizationFamilies.reindexedTensorArguments_eq_reindex f M a.inputs a.output
    (fun i => xs.get i.2)

/-- 構成14.4 の対象での比較。全域操作と量を読む `nativeStructure` は
第4章の原始名での制限を第1章の構造の制限に送る。 -/
theorem native_restrict {S T : Signature.{u}} (n : SignatureNames S T)
    (A : TensorStructure k T) :
    TensorTerm.nativeStructure (A.restrict n) = n.restrict (TensorTerm.nativeStructure A) := by
  refine Structure.ext rfl ?_ HEq.rfl HEq.rfl ?_ ?_
  · apply heq_of_eq
    funext f xs
    change (A.restrict n).total f (fun i => xs.get i.2) =
      (n.restrict (TensorTerm.nativeStructure A)).total f xs
    rw [A.restrict_total_apply, n.restrict_total_apply,
      arguments n.onSort A.carrier (n.totalArity f) xs]
    rfl
  · apply heq_of_eq
    funext p xs
    exact False.elim xs.property
  · apply heq_of_eq
    funext q xs
    change (A.restrict n).quantity q (fun i => xs.get i.2) =
      (n.restrict (TensorTerm.nativeStructure A)).quantity q xs
    rw [A.restrict_quantity_apply, n.restrict_quantity_apply,
      arguments n.onSort A.carrier (n.quantityArity q) xs]
    rfl

/-- 構成14.4・定理14.5 のテンソル方式での `Row.square`。原始宣言を名前で送る
第7章の解釈を固定係数で引き戻すと、全モデルと全線形構造保存射の評価が
その名前による制限に一致する。 -/
theorem square {P Q : TensorTheory.Presentation k} (n : SignatureNames P.signature Q.signature)
    (i : TensorTheory.Interpretation P Q) (named : i.toSubstitution = .ofNames n)
    (R : CommAlgCat.{u} k) :
    TensorTheory.modelPullback i R ⋙ tensorRead P R = tensorRead Q R ⋙ Exact.restrict n := by
  obtain ⟨j, hj⟩ := i
  change j = .ofNames n at named
  subst j
  have obj (X : SemanticChanges.TensorTheory.Models Q R) :
      TensorTerm.nativeStructure (structurePullback
        ((Substitution.ofNames (k := k) n).mapScalars (algebraMap k R)) X.obj) =
        n.restrict (TensorTerm.nativeStructure X.obj) := by
    rw [mapScalars_names, structurePullback_ofNames, native_restrict]
  refine restrict_eq n _ _ obj ?_
  intro X Y f s x
  have hx : (eqToHom (obj X)).onSort s x = x := eq_of_heq (Row.eq_apply (obj X) s x)
  exact heq_of_eq (congrArg (f.hom.onSort (n.onSort s)) hx.symm)

end SHIGURE.Transport.Exact.TensorTest
