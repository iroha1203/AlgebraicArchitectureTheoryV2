import Formal.SHIGURE.Part5.Transport.TensorValues
import Mathlib.Data.ZMod.Basic

/-!
# 定理14.2　整数の原始量の二元体での読み取り

## Implementation notes

入力が一つの原始量を指定し、出力 sort の整数を恒等写像で読む。
零との残差を係数変更後の式そのもので計算する。翻訳は名前の恒等対応とする。
-/

noncomputable section
namespace SHIGURE.Transport
open TensorRealization SemanticChanges.TensorTheory
open scoped TensorProduct

/-- 一変数量を一つ持つ署名。 -/
def quantitySignature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Unit
  totalArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity _ := ⟨[()], ()⟩

/-- 唯一の引数をそのまま読む整数上の量。 -/
def integerQuantity : TensorStructure ℤ quantitySignature where
  carrier _ := ModuleCat.of ℤ ℤ
  total f := Empty.elim f
  quantity _ := by
    letI : Fintype (TensorPosition [()]) := Fintype.ofFinite _
    exact MultilinearMap.mkPiRing ℤ (TensorPosition [()]) (1 : ℤ)

/-- 恒等対応での読み直し。 -/
abbrev quantityIdentity : SemanticChanges.TensorTheory.Substitution ℤ quantitySignature quantitySignature :=
  .ofNames (SignatureNames.identity _)

/-- 定理14.2の式で整数の 1 を送ると、原始量と零の差は二元体で消えない。 -/
theorem integer_quantity_nonzero :
    let i := quantityIdentity
    let A := integerQuantity
    let X : TensorShape quantitySignature.SortType := .arguments [()]
    let x : X.module (structurePullback i A) := PiTensorProduct.tprod ℤ (fun _ => (1 : ℤ))
    let y := shapeBaseChange A (X.rename i.onSort) ((1 : ZMod 2) ⊗ₜ[ℤ] shapeEquiv i A X x)
    let read (e : TensorExpression ℤ quantitySignature X (.sort ())) :=
      tensorScalar (ZMod 2) (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
        (((i.expression e).mapScalars (algebraMap ℤ (ZMod 2))).eval (extendStructure ℤ (ZMod 2) A) y)
    read (.quantity ()) - read (.zero _ _) ≠ 0 := by
  intro i A X x y read
  have h := tensor_sort_residual (R := ZMod 2) i A (.quantity ()) (.zero _ _)
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ) x
  have q : (structurePullback i A).quantity () (fun _ => (1 : ℤ)) = (1 : ℤ) := by
    change (TensorExpression.quantity (R := ℤ) (sig := quantitySignature) ()).eval A
      (renamedArgumentsEquiv (S := quantitySignature) A i.onSort [()]
        (PiTensorProduct.tprod ℤ (fun _ => (1 : ℤ)))) = _
    rw [renamedArgumentsEquiv_tprod, TensorExpression.eval]
    refine (PiTensorProduct.lift.tprod (φ := A.quantity ())
      (renameArguments (S := quantitySignature) A i.onSort [()] (fun _ => (1 : ℤ)))).trans ?_
    letI : Fintype (TensorPosition [()]) := Fintype.ofFinite _
    have one : renameArguments (S := quantitySignature) A i.onSort [()] (fun _ => (1 : ℤ)) =
        fun _ => (1 : ℤ) := by
      funext j
      obtain ⟨_, h⟩ := j
      cases h with
      | here => rfl
      | there h => cases h
    rw [one]
    change (MultilinearMap.mkPiRing ℤ (TensorPosition [()]) (1 : ℤ)) (fun _ => 1) = (1 : ℤ)
    simp [MultilinearMap.mkPiRing_apply]
  apply ne_of_eq_of_ne h
  have a : (TensorExpression.quantity (R := ℤ) (sig := quantitySignature) ()).eval
      (structurePullback i A) x = (1 : ℤ) :=
    (PiTensorProduct.lift.tprod (φ := (structurePullback i A).quantity ()) (fun _ => (1 : ℤ))).trans q
  rw [a]
  change algebraMap ℤ (ZMod 2) ((1 : ℤ) - 0) ≠ 0
  rw [sub_zero, map_one]
  exact one_ne_zero

end SHIGURE.Transport
