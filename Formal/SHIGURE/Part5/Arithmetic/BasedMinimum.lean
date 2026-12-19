import Formal.SHIGURE.Part5.Arithmetic.BasedRepair
import Formal.SHIGURE.Part5.Arithmetic.BasedHarmonic
import Formal.SHIGURE.Part5.Arithmetic.RepairMinimum

/-!
# 補題C.4　実係数複体での有理修復の最小性

## Implementation notes

付録 C.5 の調和射影には任意の正定値内積を表す線形同値 i, j, k を使う。
一方、最小性は整数基底 a を正規直交とする標準内積で述べる。座標関数の
既定のノルムは上限ノルムなので、`WithLp.toLp 2` でユークリッドノルムを取る。
有理修復の各座標を実数に移して基底で復元し、整数元 u と 1/g の純テンソルに
等しいことも示す。実微分の原像を存在証明から選ぶと u/g との対応が失われる。
添字の等号判定は微分の行列表示と修復多項式の計算に使い、古典論から得られる。
-/

open TensorProduct WithLp
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Module.Basis I ℤ (C.X (n-1))) (b : Module.Basis J ℤ (C.X n))
    (z : LinearMap.ker (C.d n (n+1)).hom)

/-- 補題C.4 の有理修復の実数化。付録 C.5 の指定基底を拡大し、
整数コサイクルの `rationalRepairCochain` の各座標を実数に写す。 -/
def realRepairCochain : (changeRing C ℝ).X (n-1) :=
  (a.baseChange ℝ).equivFun.symm
    (fun t => ((a.baseChange ℚ).equivFun (rationalRepairCochain C n a b z) t : ℝ))

/-- 補題C.4 の `realRepairCochain` の座標公式。付録 C.5 の有限整数基底で
計算した行列上の有理修復と実係数複体の元を結ぶ。 -/
theorem equivFun_realRepairCochain :
    (a.baseChange ℝ).equivFun (realRepairCochain C n a b z) =
      fun t => (rationalRepair (differential C n a b) (b.equivFun z.val) t : ℝ) := by
  rw [realRepairCochain, LinearEquiv.apply_symm_apply, equivFun_rationalRepairCochain]

/-- 補題C.4 の u/g の実係数での同定。指定基底と整数コサイクルから得た
整数元 u と法を用い、調和射影の条件によらず実数化を計算する。 -/
theorem realRepairCochain_eq_tmul :
    realRepairCochain C n a b z =
      (modulus (differential C n a b) : ℝ)⁻¹ ⊗ₜ[ℤ] repairCochain C n a b z := by
  apply (a.baseChange ℝ).equivFun.injective
  rw [equivFun_realRepairCochain, rationalRepair_cast, ← equivFun_repairCochain]
  funext t
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)

/-- 補題C.4 の最小ノルム解の主張。付録 C.5 の任意の正定値内積で
整数コサイクルの調和射影が消えると、有理修復の実数化は実微分の方程式を解く。
整数基底 a による標準ノルムでは、全実数解のうちこの解だけが最小となる。 -/
theorem realRepairCochain_minimum (h : harmonicPart C n i j k z = 0) :
    let y := realRepairCochain C n a b z
    ((changeRing C ℝ).d (n-1) n).hom y = (extendCycle C n ℝ z).val ∧
    ∀ x : (changeRing C ℝ).X (n-1),
      ((changeRing C ℝ).d (n-1) n).hom x = (extendCycle C n ℝ z).val →
      ‖toLp 2 ((a.baseChange ℝ).equivFun y)‖ ≤ ‖toLp 2 ((a.baseChange ℝ).equivFun x)‖ ∧
      (‖toLp 2 ((a.baseChange ℝ).equivFun x)‖ =
        ‖toLp 2 ((a.baseChange ℝ).equivFun y)‖ ↔ x = y) := by
  have hz := (harmonicPart_zero_iff C n i j k z).mp h
  obtain ⟨hy, hmin⟩ := rationalRepair_minimum _ _ ((extendCycle_zero_iff C n a b ℝ z).mp hz)
  rw [← equivFun_realRepairCochain C n a b z] at hy hmin
  constructor
  · apply (b.baseChange ℝ).equivFun.injective
    rw [← changeRing_mulVec C n a b ℝ, extendCycle_equivFun]
    exact hy
  · intro x hx
    have hm := hmin ((a.baseChange ℝ).equivFun x) (by
      rw [changeRing_mulVec, hx, extendCycle_equivFun])
    exact ⟨hm.1, hm.2.trans (a.baseChange ℝ).equivFun.injective.eq_iff⟩

end SHIGURE.IntegerRegulator
