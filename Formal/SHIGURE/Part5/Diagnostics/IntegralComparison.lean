import Formal.SHIGURE.Part5.Diagnostics.IntegralMetric
import Formal.SHIGURE.Part5.Diagnostics.IntegralCells
import Formal.SHIGURE.Part5.Arithmetic.ReflectionFinite

/-!
# 構成16.28　命題16.2 の指定比較の有限検査

## Implementation notes

粗い診断から細かい診断への比較には同じラベルの可視セル基底を使う。定理16.29 では比較の始域側の整数像を調べるため、調和射影と法は粗い側の複体から取る。
-/

open CategoryTheory Module
open scoped Classical
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

open SHIGURE.IntegerRegulator SHIGURE.IntegerRegulator.Reflection

/-- 構成16.28 の整数行列に対応する命題16.2 の比較で定理16.29 を適用する。
セルの整合 hm とラベル・支持条件 hq、hs は命題16.2 の入力。 -/
theorem comparison_reflects_iff {U : Type*} {M : Cells.{z}} (Q : Input D M U)
    (m : CellMap K M) (ρ : T → U) (hq : Q.q = ρ ∘ P.q)
    (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support) (n : ℤ) :
    let G := Q.visibleMetric
    let G' := P.visibleMetric
    let F := P.comparison Q ℤ m ρ hq hm hs
    Reflects F n ↔ ∀ l,
      let z := first F n (kernelBasis F n (G.basis n) (G'.basis (n-1)) l)
      let g := modulus (differential (Q.complex ℤ) n (G.basis (n-1)) (G.basis n))
      harmonicPart (Q.complex ℤ) n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α+1) ∣ g →
        classOf (changeRing (Q.complex ℤ) (ZMod (p ^ α))) n
          (extendCycle (Q.complex ℤ) n (ZMod (p ^ α)) z) = 0 := by
  intro G G' F
  clear_value G G' F
  exact reflects_iff_finite_checks F n (G.coord (n-1)) (G.coord n) (G.coord (n+1))
    (G.basis (n-1)) (G.basis n) (G'.basis (n-1))

end SHIGURE.Diagnostic.Input
