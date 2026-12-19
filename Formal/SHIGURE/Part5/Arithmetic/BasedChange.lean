import Formal.SHIGURE.Part5.Arithmetic.BasedTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# 付録 C.5　係数変更した微分の行列とコホモロジーの零判定

## Implementation notes

補題C.4 の実係数と定理C.5 の素数冪剰余環を同じ可換環 R で扱う。
付録 C.5 の有限整数基底を `Module.Basis.baseChange` で拡大すると、
整数行列の各成分の像を使って微分を計算できる。
コホモロジーとテンソル積の交換を仮定すると非平坦な商環に適用できなくなるため、
定義16.1 の `classOf_eq_zero_iff` で係数変更後の微分の像を直接調べる。
-/

open Matrix TensorProduct
universe u v
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (R : Type v) [CommRing R]

/-- 付録 C.5 の `changeRing` の API。指定した二つの有限整数基底を可換環 R に
拡大して微分の行列を計算する。`DecidableEq I` は行列表示のために使う。 -/
theorem changeRing_toMatrix :
    LinearMap.toMatrix (a.baseChange R) (b.baseChange R) ((changeRing C R).d (n-1) n).hom =
      (differential C n a b).map (Int.castRingHom R) := by
  ext j i
  rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply, changeRing_d,
    LinearMap.baseChange_tmul,
    Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one, Matrix.map_apply,
    differential_apply, Int.coe_castRingHom]

/-- 補題C.4・定理C.5 の微分像の計算に使う `changeRing` の API。
付録 C.5 の基底から作った行列は、係数変更後の任意の元に作用する。 -/
theorem changeRing_mulVec (x : (changeRing C R).X (n-1)) :
    (differential C n a b).map (Int.castRingHom R) *ᵥ (a.baseChange R).equivFun x =
      (b.baseChange R).equivFun (((changeRing C R).d (n-1) n).hom x) := by
  rw [← changeRing_toMatrix]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ x

/-- 付録 C.5 の `extendCycle` の API。指定した有限整数基底でのコサイクルの
各座標を可換環 R に移すと、係数変更後の基底での座標を得る。 -/
theorem extendCycle_equivFun (z : LinearMap.ker (C.d n (n+1)).hom) :
    (b.baseChange R).equivFun (extendCycle C n R z).val = fun j => (b.equivFun z.val j : R) := by
  funext j
  rw [extendCycle_val, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
    zsmul_eq_mul, mul_one, Module.Basis.equivFun_apply]

/-- 補題C.4・定理C.5 の零判定。付録 C.5 の整数コサイクルと隣接二項の有限整数基底に
対し、可換環 R に係数変更した類の消滅を R 上の行列方程式の可解性に帰着する。 -/
theorem extendCycle_zero_iff (z : LinearMap.ker (C.d n (n+1)).hom) :
    classOf (changeRing C R) n (extendCycle C n R z) = 0 ↔
      ∃ x : I → R, (differential C n a b).map (Int.castRingHom R) *ᵥ x =
        fun j => (b.equivFun z.val j : R) := by
  rw [classOf_eq_zero_iff, ← extendCycle_equivFun C n b R z]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (changeRing_mulVec C n a b R x).trans (congrArg (b.baseChange R).equivFun hx)⟩
  · rintro ⟨x, hx⟩
    refine ⟨(a.baseChange R).equivFun.symm x, (b.baseChange R).equivFun.injective ?_⟩
    rw [← changeRing_mulVec C n a b R, LinearEquiv.apply_symm_apply, hx]

end SHIGURE.IntegerRegulator
