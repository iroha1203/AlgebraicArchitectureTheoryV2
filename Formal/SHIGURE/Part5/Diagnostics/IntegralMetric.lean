import Formal.SHIGURE.Part5.Diagnostics.IntegralVisible
import Formal.SHIGURE.Part5.Arithmetic.MetricStandard
import Formal.SHIGURE.Part5.Arithmetic.BasedCriterion

/-!
# 構成16.28　整数診断の有限算術判定

## Implementation notes

可視セルを正規直交基底にする内積を選ぶ。法の計算と閉元の拡張に定義16.1 の同じ整数複体を用い、整数類を消すには実係数の判定に加え各最大素数冪の検査が必要になる。
-/

open CategoryTheory Module
open scoped Classical
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

open SHIGURE.IntegerRegulator

/-- 構成16.28 のラベル付き可視基底から作る標準内積。 -/
def visibleMetric : SHIGURE.IntegerRegulator.Metric (P.complex ℤ) :=
  Metric.standard (P.complex ℤ) (fun k => Fin (P.visibleBases k).1)
    (fun k => (P.visibleBases k).2)

/-- 構成16.28 の整数診断について定理C.5 を各次数の整数閉元に適用する。
有限性は定義16.1 の入力から得る。 -/
theorem visible_class_zero_iff (n : ℤ) (z : LinearMap.ker ((P.complex ℤ).d n (n+1)).hom) :
    let G := P.visibleMetric
    let g := modulus (differential (P.complex ℤ) n (G.basis (n-1)) (G.basis n))
    classOf (P.complex ℤ) n z = 0 ↔
      harmonicPart (P.complex ℤ) n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α+1) ∣ g →
        classOf (changeRing (P.complex ℤ) (ZMod (p ^ α))) n
          (extendCycle (P.complex ℤ) n (ZMod (p ^ α)) z) = 0 := by
  intro G
  clear_value G
  rw [classOf_eq_zero_iff]
  exact integral_iff_harmonic_and_residues _ _ _ _ _ _ _ z

end SHIGURE.Diagnostic.Input
