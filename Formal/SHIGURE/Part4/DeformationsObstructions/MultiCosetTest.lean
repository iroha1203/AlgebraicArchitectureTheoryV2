import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDifferences
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCorrectionTest

/-! # A genuinely nonconstant family of classes for Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Test.PairPoint
open MvPolynomial Algebra
variable (k : Type) [CommRing k]

/-- With only one nonzero direction, the remaining pair correction
can change the obstruction class by a nonzero amount. -/
theorem choices_differ [Nontrivial k] :
    ∃ x ∈ attainable (coords k) ⟨_,(directions k).1⟩ 0 0,
    ∃ y ∈ attainable (coords k) ⟨_,(directions k).1⟩ 0 0, x ≠ y := by
  obtain ⟨c⟩ := has_choices k
  let d : Tangent (coords k) := ⟨_,(directions k).2⟩
  let u : Tangent (coords k) := ⟨_,(directions k).1⟩
  have h : mixed (coords k) u d ∈ ambiguity (coords k) u 0 0 := by
    apply (mem_ambiguity _ _ _ _ _).mpr
    exact ⟨0,0,d,by rw [map_zero,add_zero,add_zero]⟩
  obtain ⟨x,hx,y,hy,he⟩ := (ambiguity_differences _ _ _ _ c _).mp h
  exact ⟨x,hx,y,hy,fun hxy => nonzero k (he.symm.trans (sub_eq_zero.mpr hxy))⟩

end Test.PairPoint

end SHIGURE.Mixed
