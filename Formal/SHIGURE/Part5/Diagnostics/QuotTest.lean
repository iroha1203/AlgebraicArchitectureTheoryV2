import Formal.SHIGURE.Part5.Diagnostics.QuotMap
import Formal.SHIGURE.Part5.Diagnostics.BlockCircuit

/-!
# 定理16.6　三角形の退化部分への制限

## Implementation notes

一辺の係数は制限後も検出できるが、零関数は消える。定理16.6 の制限の全射性も一点への実際の比較に適用する。
-/

open CategoryTheory CategoryTheory.Limits
open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 定理16.6 の一次の制限は例16.7 の三辺の値をそれぞれ検出する。 -/
theorem ρ_arc (z : Triangle.cells.E → ℚ) (i : Fin 3) :
    ρ₁ collapse z (arc i) = z i := by
  rw [restrictDual_apply, i₁_arc]
  exact congrFun ((llift ℚ ℚ ℚ Triangle.cells.E).symm_apply_apply z) i

/-- 例16.7 の一次では制限が零になるのは零関数に限る。 -/
theorem ρ_eq_zero (z : Triangle.cells.E → ℚ) :
    ρ₁ collapse z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext i
    have t : ρ₁ collapse z (arc i) = z i := ρ_arc z i
    rw [h] at t
    exact t.symm
  · rintro rfl
    exact map_zero _

/-- 例16.7 の定数 1 は退化部分の双対に非零の像を持つ。 -/
theorem ρ_constant : ρ₁ collapse (fun _ => 1) ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun ((ρ_eq_zero _).mp h) (0 : Fin 3))

/-- 例16.7 の細側から退化部分の双対の一次への全射。 -/
theorem ρ_onto : Function.Surjective (ρ₁ collapse) := ρ_surjective collapse compatible 1

end Point

end SHIGURE.Diagnostic.Image
