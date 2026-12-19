import Formal.SHIGURE.Part5.Diagnostics.ScalarRead
import Formal.SHIGURE.Part5.Diagnostics.ScalarClass

/-!
# 系16.16a　指定診断類の係数拡大

## Implementation notes

抽象的な一次空間の次元の一致だけでは指定類の生成を追えない。実際の可視読取値を代表とし、同じ遷移と局所状態を用いて両係数の類を比較する。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
open Operation
variable {R : L × S → L × S → Prop} (h : Preserves D R)
  (hk : Simple K) (ξ : K.E → Moves R) (p : K.V → Moves R)

/-- 系16.16a での指定された辺値の閉代表。構成16.12 の面なし条件から閉性を得る。 -/
def reading : LinearMap.ker ((P.complex 𝕜).d 1 2).hom :=
  ⟨readEdge P h 𝕜 (mismatch K R ξ p), diagnostic_closed P 𝕜 hk _⟩

/-- 系16.16a の閉代表は可視な辺で構成16.12 の実際の不一致を読む。 -/
theorem reading_val :
    (reading 𝕜 P h hk ξ p).val = readEdge P h 𝕜 (mismatch K R ξ p) := rfl

/-- 系16.16a の閉代表の類は構成16.12 の診断類である。 -/
theorem reading_class :
    classOf (P.complex 𝕜) 1 (reading 𝕜 P h hk ξ p) = diag P h 𝕜 hk ξ p := by
  rw [diag_eq_visibleClass]
  rfl

variable [CharZero 𝕜]

/-- 系16.16a の実際の不一致の有理診断は係数拡大後の診断を与える。 -/
theorem expandH_diag :
    expandH 𝕜 P (1 ⊗ₜ[ℚ] diag P h ℚ hk ξ p) = diag P h 𝕜 hk ξ p := by
  rw [← reading_class,← reading_class,expandH_tmul]
  apply congrArg (classOf _ 1)
  apply Subtype.ext
  rw [expandKer_tmul,reading_val,reading_val,expand_readEdge]

/-- 系16.16a の指定類の零性反映。標数零の体への拡大には関係完全性や可視性を課さない。 -/
theorem diag_eq_zero_iff_rational :
    diag P h 𝕜 hk ξ p = 0 ↔ diag P h ℚ hk ξ p = 0 := by
  rw [← expandH_diag, expandH_one_eq_zero_iff]

end SHIGURE.Diagnostic.Scalar
