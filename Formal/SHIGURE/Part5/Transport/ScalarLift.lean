import Formal.SHIGURE.Part5.Transport.ScalarRestriction

/-!
# 補題14.6a　各担体の線形写像と原始操作

## Implementation notes

線形写像の延長には mathlib の普遍性をそのまま使う。
延長後の操作保存は各入力の係数が 1 の場合に帰着する。
この判定は零入力も扱うため定数の保存を別の仮定としない。
-/

open CategoryTheory SHIGURE.TensorRealization
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- 係数拡張の上の線形写像と、制限した終域への線形写像の対応。 -/
def linear (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) :
    (S ⊗[R] M →ₗ[S] N) ≃ (M →ₗ[R] carrier R N) := by
  letI : Module R N := (carrier R N).isModule
  letI : IsScalarTower R S N := tower R N
  exact (LinearMap.liftBaseChangeEquiv S).symm.toEquiv

/-- 係数 1 のテンソルへの制限。 -/
theorem linear_apply {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (f : S ⊗[R] M →ₗ[S] N) (x : M) :
    linear M N f x = f ((1 : S) ⊗ₜ[R] x) := rfl

/-- 逆方向は入力の写像を係数倍する。 -/
theorem linear_symm {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (f : M →ₗ[R] carrier R N) (s : S) (x : M) :
    (linear M N).symm f (s ⊗ₜ[R] x) = s • (show N from f x) := rfl

variable {K : Type u} {M : K → ModuleCat.{u} R} {N : K → ModuleCat.{u} S} {a : Arity K}

/-- 係数拡張上の操作の保存は元の入力で検査できる。 -/
theorem operation_iff (f : ∀ i, S ⊗[R] M i →ₗ[S] N i)
    (p : TensorOperation R M a) (q : TensorOperation S N a) :
    (∀ x, f a.output (extendOperation R M S p x) = q (fun i => f i.1 (x i))) ↔
    (∀ x, linear _ _ (f a.output) (p x) =
      operation R N q (fun i => linear _ _ (f i.1) (x i))) := by
  constructor
  · intro h x
    have e := h (fun i => (1 : S) ⊗ₜ[R] x i)
    rw [extendOperation_unit] at e
    exact e
  · intro h
    have eq : (f a.output).compMultilinearMap (extendOperation R M S p) =
        q.compLinearMap (fun i => f i.1) := by
      apply multilinear_ext_unit R M S (P := N a.output)
      intro x
      change f a.output (extendOperation R M S p (fun i => (1 : S) ⊗ₜ[R] x i)) = _
      rw [extendOperation_unit]
      exact h x
    exact fun x => MultilinearMap.congr_fun eq x

end SHIGURE.Transport.Multilinear
