import Formal.SHIGURE.Part5.Diagnostics.PeriodSpan
import Formal.SHIGURE.Part5.Diagnostics.PeriodPlane

/-!
# 定理16.15　第一周期と二周期の生成性

## Implementation notes

同じ平面の第一周期だけで非零類を見落とすことと、二つの周期では見落とさないことを生成性の必要十分条件へ渡す。
-/

open CategoryTheory HomologicalComplex Module
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Period

namespace Plane
variable (Λ : Type*) [Field Λ]

/-- 定理16.15 直後の第一座標の反例で双対ホモロジーを張らないこと。 -/
theorem first_not_spanning :
    Submodule.span Λ (Set.range (fun _ : Unit => chainClass _ 1 (first Λ))) ≠ ⊤ := by
  letI := finite_X Λ 1
  intro h
  have hz := (separates_iff_span (complex Λ) 1 (fun _ : Unit => first Λ)).mpr h
  exact (first_misses_second Λ).1 (hz _ (fun _ => (first_misses_second Λ).2.1))

/-- 定理16.15 の同じ反例に第二座標を補うと全体を張る。 -/
theorem both_spanning :
    Submodule.span Λ (Set.range (fun b : Bool =>
      chainClass _ 1 (if b then second Λ else first Λ))) = ⊤ := by
  letI := finite_X Λ 1
  apply (separates_iff_span (complex Λ) 1
    (fun b : Bool => if b then second Λ else first Λ)).mp
  exact fun x h => (eq_zero_iff_both Λ x).mpr ⟨h false, h true⟩

end Plane

end SHIGURE.Diagnostic.Period
