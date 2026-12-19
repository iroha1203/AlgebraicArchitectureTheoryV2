import Formal.SHIGURE.Part5.Diagnostics.PointComplex
import Formal.SHIGURE.Part5.Diagnostics.PointPeriod
import Formal.SHIGURE.Part5.Diagnostics.TransCoker

/-!
# 例16.7　適合空間と比較の余核

## Implementation notes

五項列の左右の消滅から退化部分への制限の同型を得る。粗側の一次が零なので細側の周期が比較の余核全体を測る。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
noncomputable section
namespace SHIGURE.Diagnostic.Image
namespace Point

/-- 例16.7 の連結射は終域が零なので消える。 -/
theorem τ_zero : τ collapse compatible = 0 := by
  apply LinearMap.ext
  exact fun _ => @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero direct_H₂) _ _

/-- 例16.7 の細側から適合空間への射は同型。 -/
theorem toR_bijective : Function.Bijective (toR collapse compatible) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [← range_b_eq_ker_toR]
    apply LinearMap.range_eq_bot.mpr
    apply LinearMap.ext
    intro x
    have e : x = 0 := @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero direct_H₁) _ _
    rw [e, map_zero]
    rfl
  · apply LinearMap.range_eq_top.mp
    rw [range_toR_eq_ker_τ, τ_zero, LinearMap.ker_zero]

/-- 例16.7 の適合空間を三角形の周期に同定する。 -/
def residualPeriod : R collapse compatible ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective (toR collapse compatible) toR_bijective).symm.trans cycleEquiv

/-- 例16.7 の適合空間での周期は細側の周期に一致する。 -/
theorem residualPeriod_apply (x : (Triangle.cells.cochains ℚ).homology 1) :
    residualPeriod (toR collapse compatible x) = cycleEquiv x :=
  congrArg cycleEquiv ((LinearEquiv.ofBijective _ toR_bijective).symm_apply_apply x)

/-- 例16.7 の比較の余核から連結射の核への標準射は同型。 -/
def defectEquiv : Defect.Coker (T collapse compatible) ≃ₗ[ℚ] LinearMap.ker (τ collapse compatible) :=
  LinearEquiv.ofBijective (cokerProject collapse compatible) (by
    refine ⟨?_, cokerProject_surjective collapse compatible⟩
    intro q r
    obtain ⟨x,rfl⟩ := (T collapse compatible).range.mkQ_surjective q
    obtain ⟨y,rfl⟩ := (T collapse compatible).range.mkQ_surjective r
    intro h
    have e := congrArg Subtype.val h
    rw [cokerProject_apply, cokerProject_apply] at e
    exact congrArg _ (toR_bijective.1 e))

/-- 例16.7 の余核同型は細側の類の適合空間への像を与える。 -/
theorem defectEquiv_apply (x : (Triangle.cells.cochains ℚ).homology 1) :
    (defectEquiv (Submodule.Quotient.mk x)).val = toR collapse compatible x :=
  cokerProject_apply _ _ x

end Point

end SHIGURE.Diagnostic.Image
