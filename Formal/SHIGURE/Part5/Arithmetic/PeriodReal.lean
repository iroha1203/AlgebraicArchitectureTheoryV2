import Formal.SHIGURE.Part5.Arithmetic.PeriodFree
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# 命題C.9　整数サイクルの実係数変更

## Implementation notes

本文の内積での双対ノルムを取るため、純テンソル上で評価を保つ係数変更を行い、内積座標に移してから連続線形写像にする。商での周期は元の実複体の類で計算する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

open TensorProduct
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

/-- 命題C.9 の双対サイクルを実数に延長する。前合成の零性は純テンソルで検査する。 -/
def realCycle (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ) (c : Cycle C n) :
    Cycle (changeRing C ℝ) n := by
  refine ⟨Dual.baseChange ℝ c.val, LinearMap.mem_ker.mpr ?_⟩
  change (Dual.baseChange ℝ c.val).comp ((C.d (n-1) n).hom.baseChange ℝ) = 0
  ext x
  have h : c.val ((C.d (n-1) n).hom x) = 0 :=
    LinearMap.congr_fun (show c.val.comp (C.d (n-1) n).hom = 0 from
      LinearMap.mem_ker.mp c.property) x
  simp [h]

/-- 命題C.9 の実係数変更後の評価。 -/
theorem realCycle_apply (c : Cycle C n) (x : C.X n) :
    (realCycle C n c).val (1 ⊗ₜ[ℤ] x) = (c.val x : ℝ) := by
  change Dual.baseChange ℝ c.val ((1 : ℝ) ⊗ₜ[ℤ] x) = _
  simp

/-- 命題C.9 の指定内積での実線形汎関数。有限次元性から連続性を得る。 -/
def form (c : Cycle C n) : G.Space n →L[ℝ] ℝ :=
  ((realCycle C n c).val.comp (G.coord n).symm.toLinearMap).toContinuousLinearMap

/-- 命題C.9 の汎関数を実座標で評価する。 -/
theorem form_apply (c : Cycle C n) (x : G.Space n) :
    form G n c x = (realCycle C n c).val ((G.coord n).symm x) := rfl

end Period

end SHIGURE.IntegerRegulator
