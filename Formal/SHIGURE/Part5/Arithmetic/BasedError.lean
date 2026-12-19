import Formal.SHIGURE.Part5.Arithmetic.BasedRecover
import Formal.SHIGURE.Part5.Arithmetic.BasedRepair

/-!
# 定理C.5　整数複体上の誤差の閉性

## Implementation notes

合同解の整数代表を指定基底に戻し、次の項が無ねじれであることを使って、法で割った誤差の閉性を複体で確認する。法で割る操作を係数変更と交換する必要はない。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)
    (s : ∀ p : (modulus (differential C n a b)).primeFactors,
      (changeRing C (ZMod (primePart (modulus (differential C n a b)) p))).X (n-1))
    (hs : ∀ p, let R := ZMod (primePart (modulus (differential C n a b)) p)
      ((changeRing C R).d (n-1) n).hom (s p) = (extendCycle C n R z).val)

/-- 定理C.5 の合同解の整数代表。各座標で中国剰余定理を使う。 -/
def crtCochain : C.X (n-1) :=
  a.equivFun.symm (representative (differential C n a b) (residueCoordinates C n a b s))

/-- 定理C.5 の誤差 y。各整数座標で法による除算を行う。 -/
def errorCochain : C.X n :=
  b.equivFun.symm (errorQuotient (differential C n a b) (b.equivFun z.val)
    (residueCoordinates C n a b s))

include hs in
/-- 定理C.5 の合同方程式から整数複体上で誤差等式を得る。 -/
theorem errorCochain_eq :
    z.val - (C.d (n-1) n).hom (crtCochain C n a b s) =
      (modulus (differential C n a b) : ℤ) • errorCochain C n a b z s := by
  apply b.equivFun.injective
  rw [map_sub, ← differential_mulVec C n a b, map_zsmul, crtCochain, errorCochain,
    a.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply]
  exact errorQuotient_spec _ _ _ (residueCoordinates_spec C n a b z s hs)

include hs in
/-- 定理C.5 の誤差 y は閉元。付録 C.5 の次の自由加群には無ねじれ性だけを使う。 -/
theorem errorCochain_closed [Module.IsTorsionFree ℤ (C.X (n+1))] :
    (C.d n (n+1)).hom (errorCochain C n a b z s) = 0 := by
  have he := congrArg (C.d n (n+1)).hom (errorCochain_eq C n a b z s hs)
  have hz : (C.d n (n+1)).hom z.val = 0 := z.property
  have hd : (C.d n (n+1)).hom ((C.d (n-1) n).hom (crtCochain C n a b s)) = 0 :=
    ConcreteCategory.congr_hom (C.d_comp_d (n-1) n (n+1)) _
  rw [map_sub, hz, hd, sub_zero, map_zsmul] at he
  have hg : (modulus (differential C n a b) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos _).ne'
  rw [← int_smul_eq_zsmul (inferInstance : Module ℤ (C.X (n+1)))] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hg

include hs in
/-- 定理C.5 の誤差の実類。元の実類が零なら補題C.4 を適用できる。 -/
theorem errorCochain_real (y : LinearMap.ker (C.d n (n+1)).hom)
    (hy : y.val = errorCochain C n a b z s)
    (h : classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0) :
    classOf (changeRing C ℝ) n (extendCycle C n ℝ y) = 0 := by
  apply (extendCycle_zero_iff C n a b ℝ y).mpr
  have e := errorCochain_eq C n a b z s hs
  rw [← hy] at e
  have eq := congrArg b.equivFun e
  rw [map_sub, ← differential_mulVec C n a b, map_zsmul] at eq
  exact residual_in_range _ _ _ _ eq ((extendCycle_zero_iff C n a b ℝ z).mp h)

/-- 定理C.5 の復元は整数代表に補題C.4 の修復元を足す操作である。 -/
theorem recoverCochain_eq (y : LinearMap.ker (C.d n (n+1)).hom)
    (hy : y.val = errorCochain C n a b z s) :
    recoverCochain C n a b z s = crtCochain C n a b s + repairCochain C n a b y := by
  apply a.equivFun.injective
  rw [recoverCochain_equivFun, recover_eq, map_add, equivFun_repairCochain, hy,
    crtCochain, errorCochain, a.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply]

end SHIGURE.IntegerRegulator
