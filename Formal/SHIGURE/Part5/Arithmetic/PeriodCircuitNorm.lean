import Formal.SHIGURE.Part5.Arithmetic.PeriodCircuit
import Formal.SHIGURE.Part5.Arithmetic.PeriodHarmonic
import Formal.SHIGURE.Part5.Arithmetic.TriangleOne

/-!
# 例16.30　無面三角形の周回サイクルの双対ノルム

## Implementation notes

命題C.9 は実係数変更後の空間全体での作用素ノルムを使う。調和直線への
制限だけではこの値が確定しないため、整数格子の全格子性から周期汎関数を
対角元との内積に同定し、内積による双対への埋め込みの等長性を使う。
-/

universe u
namespace SHIGURE.IntegerRegulator.Period
open SHIGURE.Diagnostic.Period Two

/-- 命題C.9 の `form` の同定に使う補題。整数格子の全格子性は
定理C.7 の有限整数基底から `Metric.full` で得る。候補 `f` には
整数元での評価の一致だけを要求する。 -/
theorem form_eq_of_embed {C : CochainComplex (ModuleCat.{u} ℤ) ℤ} (G : Metric C) (n : ℤ)
    (c : Cycle C n) (f : G.Space n →L[ℝ] ℝ)
    (hf : ∀ z : C.X n, f (embed C n (G.coord n) z) = (c.val z : ℝ)) :
    form G n c = f := by
  apply ContinuousLinearMap.ext_on (s := (G.lattice n : Set (G.Space n)))
  · rw [IsZLattice.span_top, Submodule.top_coe]
    exact dense_univ
  · rintro _ ⟨z, rfl⟩
    rw [hf, form_apply, embed_apply, LinearEquiv.symm_apply_apply, realCycle_apply]

/-- 例16.30 の三辺の和は対角元との内積である。例C.8 の標準内積での
整数辺上の計算 `inner_diagonal` を `form_eq_of_embed` に適用する。 -/
theorem form_circuit :
    form (metric triangle) 1 circuit = innerSL ℝ (edgeEmbed (fun _ => 1)) := by
  apply form_eq_of_embed
  intro z
  rw [innerSL_apply_apply, real_inner_comm]
  exact inner_diagonal z

/-- 例16.30 で命題C.9 に用いる双対ノルム。三角形は例C.8 の
標準内積を持ち、選んだ基底代表は `circuitBasis_apply` による。 -/
theorem norm_circuit : ‖form (metric triangle) 1 circuit‖ = Real.sqrt 3 := by
  rw [form_circuit, innerSL_apply_norm, norm_eq_sqrt_real_inner, inner_diagonal]
  norm_num

end SHIGURE.IntegerRegulator.Period
