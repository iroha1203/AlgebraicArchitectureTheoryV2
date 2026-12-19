import Formal.SHIGURE.Part5.Diagnostics.ScalarResidual
import Formal.SHIGURE.Part5.Diagnostics.PeriodKernel
import Formal.SHIGURE.Part5.Operations.GraphReflect

/-!
# 系16.16a　指定された不一致についての五条件同値

## Implementation notes

読取値、双対サイクル、有理診断、実際の障害、整数補正の全てに同じ遷移と局所状態を使う。全空間の消滅を課すと、指定類だけが消える場合に適用できない。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [RCLike 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
open Operation
variable {R : L × S → L × S → Prop} (h : Preserves D R)
  (hk : Simple K) (ξ : K.E → Moves R) (p : K.V → Moves R)

open Hodge
variable {U V Y : Type*}
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup Y]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 Y]
  (i : (P.complex 𝕜).X 0 ≃ₗ[𝕜] U) (j : (P.complex 𝕜).X 1 ≃ₗ[𝕜] V)
  (k : (P.complex 𝕜).X 2 ≃ₗ[𝕜] Y)

open Period

/-- 系16.16a で全ての双対サイクルが消す指定診断は、ちょうど有理係数で消えるもの。 -/
theorem all_periods_iff :
    (∀ z : Cycle (P.complex 𝕜) 1, pairing (P.complex 𝕜) 1 (diag P h 𝕜 hk ξ p)
      (chainClass (dualChain (P.complex 𝕜)) 1 z) = 0) ↔ diag P h ℚ hk ξ p = 0 := by
  rw [← eq_zero_iff_forall_pairing,diag_eq_zero_iff_rational]

/-- 系16.16a の五条件同値。実・複素の任意の内積座標を取り、定理16.13 の関係完全性と
全非橋辺の可視性を用いて指定した有理診断の消滅から実際の補正に戻る。 -/
theorem five_conditions (hc : Complete D R)
    (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ s : (P.visible a).E, s.val = f) :
    List.TFAE [
      magnitude 𝕜 P h hk ξ p i j k = 0,
      ∀ z : Cycle (P.complex 𝕜) 1, pairing (P.complex 𝕜) 1 (diag P h 𝕜 hk ξ p)
        (chainClass (dualChain (P.complex 𝕜)) 1 z) = 0,
      diag P h ℚ hk ξ p = 0,
      obstruction K R ξ p = 0,
      ∃ n, diff K R n = mismatch K R ξ p] := by
  have he := reflection P h hc hk hvis ξ p
  tfae_have 1 ↔ 2 := (magnitude_eq_zero_iff 𝕜 P h hk ξ p i j k).trans
    (eq_zero_iff_forall_pairing _ _ _)
  tfae_have 2 ↔ 3 := all_periods_iff 𝕜 P h hk ξ p
  tfae_have 3 ↔ 4 := he.1
  tfae_have 4 ↔ 5 := he.2
  tfae_finish

end SHIGURE.Diagnostic.Scalar
