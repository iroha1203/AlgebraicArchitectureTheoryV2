import Formal.SHIGURE.Part5.Diagnostics.ScalarDiagnostic
import Formal.SHIGURE.Part5.Diagnostics.HodgeInput

/-!
# 系16.16a　整数補正の残差の下界

## Implementation notes

実・複素の係数体での最小化は全ての診断補正を許す。達成点を整数操作に持ち上げることは仮定せず、指定した補正の読み取りに下界を適用する。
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

/-- 系16.16a の実際の不一致を読んだ後の調和成分のノルム。
定義16.1 の有限性と選んだ内積を用いる。 -/
def magnitude : ℝ :=
  letI := P.finite_coordinates 𝕜 _ i
  letI := P.finite_coordinates 𝕜 _ j
  letI := P.finite_coordinates 𝕜 _ k
  ‖(projection (P.complex 𝕜) 1 i j k (reading 𝕜 P h hk ξ p)).val‖

/-- 系16.16a の最小値を不一致の読取値から射影で計算する。 -/
theorem magnitude_eq :
    magnitude 𝕜 P h hk ξ p i j k =
      (letI := P.finite_coordinates 𝕜 _ i
       letI := P.finite_coordinates 𝕜 _ j
       letI := P.finite_coordinates 𝕜 _ k
       ‖(projection (P.complex 𝕜) 1 i j k (reading 𝕜 P h hk ξ p)).val‖) := rfl

/-- 系16.16a の調和成分のノルムは指定診断の全ての補正にわたる最小残差。 -/
theorem magnitude_isLeast :
    IsLeast (Set.range (fun c : (P.complex 𝕜).X 0 =>
      ‖j ((reading 𝕜 P h hk ξ p).val - (P.complex 𝕜).d 0 1 c)‖))
      (magnitude 𝕜 P h hk ξ p i j k) :=
  (P.harmonic_residual 𝕜 1 i j k (reading 𝕜 P h hk ξ p)).2

/-- 系16.16a の全ての実際の整数補正についての可換性と下界。
構成16.12 のラベル保存と単純性を用い、非橋辺可視性と関係完全性は不要。 -/
theorem integer_bound (n : K.V → Moves R) :
    readEdge P h 𝕜 (diff K R n) = (P.complex 𝕜).d 0 1 (readVertex P h 𝕜 n) ∧
      magnitude 𝕜 P h hk ξ p i j k ≤ ‖j (readEdge P h 𝕜 (mismatch K R ξ p - diff K R n))‖ := by
  refine ⟨read_diff P h 𝕜 n, (magnitude_isLeast 𝕜 P h hk ξ p i j k).2 ?_⟩
  refine ⟨readVertex P h 𝕜 n,?_⟩
  dsimp only
  rw [reading_val,map_sub (readEdge P h 𝕜),read_diff]

/-- 系16.16a の指定類についてのノルム零判定。調和代表の一意性から従う。 -/
theorem magnitude_eq_zero_iff :
    magnitude 𝕜 P h hk ξ p i j k = 0 ↔ diag P h 𝕜 hk ξ p = 0 := by
  letI := P.finite_coordinates 𝕜 _ i
  letI := P.finite_coordinates 𝕜 _ j
  letI := P.finite_coordinates 𝕜 _ k
  rw [← reading_class]
  exact norm_projection_eq_zero_iff (P.complex 𝕜) 1 i j k _

end SHIGURE.Diagnostic.Scalar
