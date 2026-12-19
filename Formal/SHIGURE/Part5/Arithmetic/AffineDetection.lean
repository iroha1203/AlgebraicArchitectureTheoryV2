import Formal.SHIGURE.Part5.Arithmetic.AffinePair
import Formal.SHIGURE.Part5.Arithmetic.AffineResidue
import Formal.SHIGURE.Part5.Arithmetic.ScopedStandard

/-!
# 例16.30　二倍比較の有限検査

## Implementation notes

定理16.29 の条件 3 に例の基底対を直接渡す。実調和射影には構成16.28 が頂点から生成する内積を用い、合同条件では候補辺と面における平行移動の指定座標を使う。これにより基底対のどの条件が失敗したかを追跡できる。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open SHIGURE.Ariadne.Integral SHIGURE.Diagnostic SHIGURE.IntegerRegulator
open SHIGURE.IntegerRegulator.Reflection

/-- 例16.30 の一頂点の核は平行移動の整数基底を持つ。有限性は有限セル表示から得る。 -/
def geometry : SHIGURE.IntegerRegulator.Metric (integral 1) :=
  metric design (diagram 1) Set.univ finite_cells (fun _ => 1)
    (fun x => (Module.Basis.singleton (Fin 1) ℤ).map (entry 1 x).toIntLinearEquiv)

/-- 例16.30 の基底対は定理16.29 の実調和条件を満たす。 -/
theorem pairBasis_harmonic (i : Fin 1) :
    harmonicPart (integral 1) 2 (geometry.coord 1) (geometry.coord 2) (geometry.coord 3)
      (first (integralComparison 1) 2 (pairBasis i)) = 0 := by
  rw [pairBasis_apply, first_reflectionPair]
  exact harmonic_zero geometry

/-- 例16.30 の定理16.29 による検出。唯一の基底対が法 4 の条件に反する。 -/
theorem not_reflects_of_residue : ¬ Reflects (integralComparison 1) 2 := by
  intro h
  have e := (reflects_iff_checks _ _ (geometry.coord 1) (geometry.coord 2) (geometry.coord 3)
    (oneBasis 1) (twoBasis 1) pairBasis).mp h 0
  rw [pairBasis_apply] at e
  obtain ⟨hp, hd, hn, hz⟩ := reflectionPair_detected
  exact hz (e.2 2 2 hp (by decide) hd hn)

end SHIGURE.Ariadne.IntegerAffine
