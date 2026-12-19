import Formal.SHIGURE.Part5.Operations.IntegralRaised
import Formal.SHIGURE.Part5.Diagnostics.IntegralMetric
import Formal.SHIGURE.Part5.Arithmetic.ReflectionFinite

/-!
# 構成16.28　構成16.12 の整数比較への適用

## Implementation notes

実操作の整数比較とその診断の基底をそれぞれ指定し、任意の閉元に対する反映を同じ指定比較で検査する。ラベル保存だけを要するので定理16.13 の関係完全性を問う前にも適用できる。
-/

open CategoryTheory Module
open scoped Classical
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop}

open SHIGURE.IntegerRegulator SHIGURE.IntegerRegulator.Reflection

/-- 構成16.28 の関係成分基底から作る構成16.12 の標準内積。 -/
def raisedMetric (R : L × S → L × S → Prop) :
    SHIGURE.IntegerRegulator.Metric (Three.complex (raised.{u,v,z} K R)) :=
  Metric.standard _ (fun k => Fin (raisedBases P R k).1) (fun k => (raisedBases P R k).2)

/-- 構成16.28 の実操作の比較について、定理16.29 の反映条件を検査する。
単純グラフ hk とラベル保存 h は構成16.12 の入力。 -/
theorem F_reflects_iff (h : Preserves D R) (hk : Simple K) (n : ℤ) :
    let G := raisedMetric P R
    let G' := P.visibleMetric
    let F := F P h ℤ hk
    Reflects F n ↔ ∀ l,
      let z := first F n (kernelBasis F n (G.basis n) (G'.basis (n-1)) l)
      let g := modulus (differential (Three.complex (raised.{u,v,z} K R)) n (G.basis (n-1)) (G.basis n))
      harmonicPart (Three.complex (raised.{u,v,z} K R)) n (G.coord (n-1)) (G.coord n) (G.coord (n+1)) z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α+1) ∣ g →
        classOf (changeRing (Three.complex (raised.{u,v,z} K R)) (ZMod (p ^ α))) n
          (extendCycle (Three.complex (raised.{u,v,z} K R)) n (ZMod (p ^ α)) z) = 0 := by
  intro G G' F
  clear_value G G' F
  exact reflects_iff_finite_checks F n (G.coord (n-1)) (G.coord n) (G.coord (n+1))
    (G.basis (n-1)) (G.basis n) (G'.basis (n-1))

end SHIGURE.Diagnostic.Operation
