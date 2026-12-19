import Formal.SHIGURE.Part5.Arithmetic.PeriodReal

/-!
# 命題C.9　調和成分での整数周期

## Implementation notes

実係数変更で得た双対サイクルに定理16.15 のペアリングを適用する。定理16.16 で調和成分の類が元の類と一致するため、直交射影後にも周期が変わらない。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period

open TensorProduct
variable {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)

/-- 命題C.9 の評価。内積の指定と整数コサイクル以外に直交性の仮定を要しない。 -/
theorem form_harmonic (c : Cycle C n) (z : Closed C n) :
    form G n c (harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z).val =
    (c.val z.val : ℝ) := by
  let D := changeRing C ℝ
  let h := harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z
  let y := Hodge.harmonicCycle D n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) h
  have he : classOf D n y = classOf D n (extendCycle C n ℝ z) :=
    Hodge.harmonicClass_projection D n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) _
  rw [form_apply]
  change (realCycle C n c).val y.val = _
  rw [← pairing_class D n y, he, pairing_class]
  exact realCycle_apply n c z.val

/-- 命題C.9 の双対ノルムによる下界。非零整数周期の絶対値は少なくとも 1。 -/
theorem one_le_norm_mul (c : Cycle C n) (z : Closed C n) (hz : c.val z.val ≠ 0) :
    1 ≤ ‖form G n c‖ * ‖harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z‖ := by
  let h := harmonicPart C n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z
  refine le_trans ?_ ((form G n c).le_opNorm h.val)
  rw [show form G n c h.val = _ from form_harmonic G n c z, Real.norm_eq_abs]
  exact_mod_cast (show (1 : ℤ) ≤ |c.val z.val| by have hp := abs_pos.mpr hz; omega)

end Period

end SHIGURE.IntegerRegulator
