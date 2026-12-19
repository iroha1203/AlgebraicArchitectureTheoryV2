import Formal.SHIGURE.Part5.Arithmetic.BasedChange
import Mathlib.Data.Real.Basic

/-!
# 補題C.4　整数複体の修復元と有理修復の分母

## Implementation notes

付録 C.5 の隣接二項の有限整数基底で修復多項式を評価し、逆座標写像で
複体の元を得る。有理解を存在証明から選ぶと整数修復元との関係を失うため、
同じ基底を有理数に拡大し、整数修復元を法で割った純テンソルと同定する。
添字の決定可能な等号は微分行列と特性多項式の計算に使う。
-/

open TensorProduct
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)

/-- 補題C.4 の整数元 u。指定した有限整数基底でコサイクルに
修復行列を作用させ、元の複体の次数 n−1 に戻す。 -/
def repairCochain : C.X (n-1) :=
  a.equivFun.symm (repair (differential C n a b) (b.equivFun z.val))

/-- 補題C.4 の `repairCochain` の API。整数コサイクルから得た u の
指定基底での座標を修復多項式の計算に結ぶ。 -/
theorem equivFun_repairCochain :
    a.equivFun (repairCochain C n a b z) =
      repair (differential C n a b) (b.equivFun z.val) :=
  a.equivFun.apply_symm_apply _

/-- 補題C.4 の整数修復等式。付録 C.5 の実微分像への所属を実係数の
コホモロジー類の消滅で表すと、指定基底で構成した u が法倍の原像になる。 -/
theorem d_repairCochain (h : classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0) :
    (C.d (n-1) n).hom (repairCochain C n a b z) =
      (modulus (differential C n a b) : ℤ) • z.val := by
  apply b.equivFun.injective
  rw [← differential_mulVec C n a b, equivFun_repairCochain, map_zsmul]
  exact repair_of_range _ _ ((extendCycle_zero_iff C n a b ℝ z).mp h)

/-- 補題C.4 の有理修復候補。付録 C.5 の整数基底を有理数に拡大し、
同じ整数コサイクルから計算した有理座標を複体の元に戻す。 -/
def rationalRepairCochain : (changeRing C ℚ).X (n-1) :=
  (a.baseChange ℚ).equivFun.symm
    (rationalRepair (differential C n a b) (b.equivFun z.val))

/-- 補題C.4 の `rationalRepairCochain` の API。整数コサイクルから得た
有理修復候補の基底座標を行列上の有理修復に結ぶ。 -/
theorem equivFun_rationalRepairCochain :
    (a.baseChange ℚ).equivFun (rationalRepairCochain C n a b z) =
      rationalRepair (differential C n a b) (b.equivFun z.val) :=
  (a.baseChange ℚ).equivFun.apply_symm_apply _

/-- 補題C.4 の u/g の同定。付録 C.5 の整数基底とコサイクルから作る
有理修復候補は、整数元 u と法の逆数との純テンソルである。 -/
theorem rationalRepairCochain_eq_tmul :
    rationalRepairCochain C n a b z =
      (modulus (differential C n a b) : ℚ)⁻¹ ⊗ₜ[ℤ] repairCochain C n a b z := by
  apply (a.baseChange ℚ).equivFun.injective
  rw [equivFun_rationalRepairCochain, rationalRepair_eq_inv_smul, ← equivFun_repairCochain]
  funext i
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- 補題C.4 の有理修復等式。付録 C.5 の整数コサイクルの実係数の類が
消えると、指定基底で得た有理修復の微分が元のコサイクルの有理像になる。 -/
theorem d_rationalRepairCochain (h : classOf (changeRing C ℝ) n (extendCycle C n ℝ z) = 0) :
    ((changeRing C ℚ).d (n-1) n).hom (rationalRepairCochain C n a b z) =
      (extendCycle C n ℚ z).val := by
  apply (b.baseChange ℚ).equivFun.injective
  rw [← changeRing_mulVec C n a b ℚ, equivFun_rationalRepairCochain, extendCycle_equivFun]
  exact rationalRepair_of_range _ _ ((extendCycle_zero_iff C n a b ℝ z).mp h)

/-- 補題C.4 の既約分母の整除性。指定した整数基底を拡大した各座標では、
任意の整数コサイクルの修復候補に対して実係数の零性を使わずに成り立つ。 -/
theorem rationalRepairCochain_den_dvd (i : I) :
    ((a.baseChange ℚ).equivFun (rationalRepairCochain C n a b z) i).den ∣
      modulus (differential C n a b) := by
  rw [equivFun_rationalRepairCochain]
  exact rationalRepair_den_dvd _ _ i

end SHIGURE.IntegerRegulator
