import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics
import Formal.SHIGURE.Part2.Tensor.UniversalTerms

/-!
# 定理14.2　テンソル実現の普遍入力

## Implementation notes

命題4.10 は同じ変数を繰り返す項にも適用できる。理論変更後の元の加群で
形式的な入力を作り、係数変更と引き戻しを交換した側の任意の入力での
等式と比較する。テンソル式の代入と項の評価を区別する。
-/

universe u
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace SHIGURE.Transport
open TensorRealization SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {S T : Signature.{u}}
  (i : SemanticChanges.TensorTheory.Substitution k S T) (A : TensorStructure k T)
  {Γ : List S.SortType} {s : S.SortType}

/-- 元の構造からの実現と引き戻しを比較し、すべての係数代数上での項の等式を
指定された有限和での差の消滅に帰着する。 -/
theorem native_tensor_law (t t' : TensorTerm S Γ s) :
    let D := structurePullback i A
    (∀ (n : TensorPosition Γ → ℕ) (m : ∀ j : TensorPosition Γ, Fin (n j) → D.carrier j.1),
      t.eval (extendStructure k (MvPolynomial ((j : TensorPosition Γ) × Fin (n j)) k) D)
          (formalInput D n m) -
        t'.eval (extendStructure k (MvPolynomial ((j : TensorPosition Γ) × Fin (n j)) k) D)
          (formalInput D n m) = 0) ↔
    (∀ (R : Type u) [CommRing R] [Algebra k R],
      let E := structurePullback (i.mapScalars (algebraMap k R)) (extendStructure k R A)
      ∀ x : (j : TensorPosition Γ) → E.carrier j.1, t.eval E x = t'.eval E x) := by
  intro D
  refine (universal_term_equation_iff D t t').trans ?_
  have h (R : Type u) [CommRing R] [Algebra k R] :
      extendStructure k R D =
        structurePullback (i.mapScalars (algebraMap k R)) (extendStructure k R A) :=
    Functor.congr_obj (coefficient_square (R := R) i) A
  constructor
  · intro test R _ _ E
    unfold E
    rw [← h R]
    exact test R
  · intro test R _ _
    have eqn := test R
    dsimp only at eqn
    rw [← h R] at eqn
    exact eqn

end SHIGURE.Transport
