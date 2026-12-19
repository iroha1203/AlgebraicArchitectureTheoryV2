import Formal.SHIGURE.Part5.Diagnostics.DefectSix
import Formal.SHIGURE.Part5.Diagnostics.TriangleCohomology

/-!
# 例16.4　完全な相殺

## Implementation notes

中項を面なし三角形の周期の値域とし、両端を零部分空間とする。核と商の両方を元の有理数に同定する。
-/

open Module
noncomputable section
namespace SHIGURE.Diagnostic.Defect

namespace Example

/-- 例16.4 の両端に使う零空間。 -/
abbrev ZeroSpace := (⊥ : Submodule ℚ ℚ)

/-- 例16.4 の前段。 -/
def first : ZeroSpace →ₗ[ℚ] ℚ := 0

/-- 例16.4 の後段。 -/
def last : ℚ →ₗ[ℚ] ZeroSpace := 0

/-- 例16.4 の相殺写像の定義域。 -/
def source : ℚ ≃ₗ[ℚ] last.ker :=
  LinearEquiv.ofTop _ (LinearMap.ker_zero (R := ℚ) (M := ℚ) (M₂ := ↥ZeroSpace)) |>.symm

/-- 例16.4 の相殺写像の値域。 -/
def target : Coker first ≃ₗ[ℚ] ℚ :=
  Submodule.quotEquivOfEqBot _ LinearMap.range_zero

/-- 例16.4 の同定の下で相殺写像は恒等。 -/
theorem cancel_id : target.toLinearMap.comp ((cancel first last).comp source.toLinearMap) =
    LinearMap.id := by
  exact LinearMap.ext fun _ => rfl

/-- 例16.4 の実際の相殺は面なし三角形の周期 1 を保つ。 -/
theorem cancels_one :
    target (cancel first last (source
      (Triangle.periodEquiv ℚ (Triangle.toClass ℚ (Triangle.first ℚ 1))))) = 1 := by
  rw [Triangle.periodEquiv_apply, Triangle.period_first]
  exact LinearMap.congr_fun cancel_id 1

/-- 例16.4 の相殺写像は零写像でない。 -/
theorem cancel_ne_zero : cancel first last ≠ 0 := by
  intro h
  have q := cancels_one
  rw [h, LinearMap.zero_apply, map_zero] at q
  exact zero_ne_one q

end Example

end SHIGURE.Diagnostic.Defect
