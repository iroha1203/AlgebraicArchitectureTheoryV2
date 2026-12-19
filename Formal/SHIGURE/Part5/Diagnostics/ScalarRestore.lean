import Formal.SHIGURE.Part5.Diagnostics.ScalarFive

/-!
# 系16.16a　調和成分の消滅からの整数操作復元

## Implementation notes

最小化で選ばれた診断補正を整数とみなす方法では、有理数から整数への持ち上げが得られない。指定した有理診断の零性へ戻り、定理16.13 の全域木による補正で全頂点に作用させる。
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

/-- 系16.16a の実際の復元。定理16.13 の二条件の下で、調和成分のノルム零から
構成16.12 の実際の操作を復元し、全ての遷移を実現する。 -/
theorem execute_of_magnitude_eq_zero (hc : Complete D R)
    (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ s : (P.visible a).E, s.val = f)
    (hz : magnitude 𝕜 P h hk ξ p i j k = 0) :
    let n := correction P h hc (mismatch K R ξ p)
    let q := fun v => (restore R n v).support.toList.foldl
      (fun y l => y + restore R n v l • step R l) (p v)
    q = p + n ∧ ∀ e, transition K R ξ (K.s e) (K.t e) (q (K.s e)) = q (K.t e) := by
  have hq := (diag_eq_zero_iff_rational 𝕜 P h hk ξ p).mp
    ((magnitude_eq_zero_iff 𝕜 P h hk ξ p i j k).mp hz)
  exact execute_correction P h hc hk hvis ξ p hq

/-- 系16.16a の補正可能性と調和成分の消滅の同値を五条件から取り出す。
仮定は定理16.13 の関係完全性と全非橋辺の可視性。 -/
theorem magnitude_eq_zero_iff_repair (hc : Complete D R)
    (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
      ∀ a : Label D.value, ∃ s : (P.visible a).E, s.val = f) :
    magnitude 𝕜 P h hk ξ p i j k = 0 ↔ ∃ n, diff K R n = mismatch K R ξ p :=
  (five_conditions 𝕜 P h hk ξ p i j k hc hvis).out 0 4

end SHIGURE.Diagnostic.Scalar
