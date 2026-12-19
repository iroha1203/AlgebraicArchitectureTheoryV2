import Formal.SHIGURE.Part5.Diagnostics.ScalarCells
import Formal.SHIGURE.Part5.Operations.CircuitRepair

/-!
# 系16.16a　実際の操作からの係数拡大

## Implementation notes

補正と不一致は整数操作群で与え、各可視座標で構成16.12 の有理化を経て同じ値が得られることを示す。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

open Operation

variable {R : L × S → L × S → Prop} (h : Preserves D R)

/-- 系16.16a の整数補正の有理読取りを係数拡大すると、指定体での読取りに一致する。 -/
theorem expand_readVertex (n : K.V → Moves R) :
    expandV 𝕜 P (1 ⊗ₜ[ℚ] readVertex P h ℚ n) = readVertex P h 𝕜 n := by
  funext a x
  rw [expandV_tmul,readVertex_apply,readVertex_apply,mul_one]
  norm_cast

/-- 系16.16a の実際の不一致の読取りを各辺で係数拡大する。 -/
theorem expand_readEdge (g : K.E → Moves R) :
    expandE 𝕜 P (1 ⊗ₜ[ℚ] readEdge P h ℚ g) = readEdge P h 𝕜 g := by
  funext a e
  rw [expandE_tmul,readEdge_apply,readEdge_apply,mul_one]
  norm_cast

open Triangle Operation.Circuit

/-- 例16.14 の周期 1 の辺値は係数拡大後も非零類を与える。 -/
theorem expanded_pulse :
    toClass 𝕜 (expandE 𝕜 input (1 ⊗ₜ[ℚ] readEdge input preserves ℚ pulse)) ≠ 0 := by
  rw [expand_readEdge,read_pulse]
  exact first_one_ne_zero 𝕜

/-- 例16.14 の第二の遷移は係数拡大後も同じ整数補正で微分像に入る。 -/
theorem expanded_balanced :
    expandE 𝕜 input (1 ⊗ₜ[ℚ] readEdge input preserves ℚ balanced) =
      (input.complex 𝕜).d 0 1 (readVertex input preserves 𝕜 fixState) := by
  have hfix := fixState_diff
  rw [mismatch_zero] at hfix
  rw [expand_readEdge,← hfix,read_diff]

end SHIGURE.Diagnostic.Scalar
