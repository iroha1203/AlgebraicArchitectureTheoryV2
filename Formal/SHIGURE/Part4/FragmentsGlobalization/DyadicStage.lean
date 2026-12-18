import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicProjection

/-! # The two-generator stages of the primitive extension -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

/-- The nth free stage keeps the integer and the current generator. -/
def stage (n : ℕ) : ℤ × ℤ →ₗ[ℤ] E a :=
  (includeInt a).coprod ((sectionMap a).comp (LinearMap.toSpanSingleton ℤ _ (e ℤ n)))

/-- Coordinates on the stage in the quotient. -/
theorem stage_apply (n : ℕ) (p : ℤ × ℤ) :
    stage a n p = includeInt a p.1 + sectionMap a (p.2 • e ℤ n) := rfl

/-- The quotient detects the second coordinate, then the integer
inclusion detects the first. -/
theorem stage_mono (n : ℕ) : Function.Injective (stage a n) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨m,r⟩ h
  change includeInt a m + sectionMap a (r • e ℤ n) = 0 at h
  have k := congrArg (quotient a) h
  rw [map_add,(exact_pair a).apply_apply_eq_zero,zero_add,quotient_section,map_zero] at k
  have eq := fraction_val r n
  rw [k] at eq
  have hz : (r : ℚ) / 2^n = 0 := eq.symm
  have hr : r = 0 := Int.cast_eq_zero.mp
    ((div_eq_zero_iff.mp hz).resolve_right (by positivity))
  rw [hr,zero_smul,map_zero,add_zero] at h
  exact Prod.ext (mono a (h.trans (map_zero _).symm)) hr

/-- Each element of the presented extension already appears at a finite stage. -/
theorem covered (q : E a) : ∃ n, ∃ p, stage a n p = q := by
  obtain ⟨⟨m,x⟩,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (relations a)) q
  obtain ⟨n,hn⟩ := collect ℤ x
  obtain ⟨r,y,h⟩ := hn n le_rfl
  refine ⟨n,(m+evaluate a y,r),?_⟩
  change includeInt a (m+evaluate a y) + sectionMap a (r • e ℤ n) = project a (m,x)
  rw [project_pair,h,map_add,map_add,obstruction,add_assoc,add_comm (includeInt a (evaluate a y))]

end Extension

end SHIGURE.Dyadic
