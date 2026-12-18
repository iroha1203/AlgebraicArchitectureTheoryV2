import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleRepeat

/-! # No additional relations from three distinct indices (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- The ordered cocycle condition is exactly alternation. -/
theorem closed_iff (a : Array1) :
    delta nerve M 1 (table a) = 0 ↔
      (∀ i, a i i = 0) ∧ ∀ i j, a j i = -a i j := by
  refine ⟨alternating a,?_⟩
  rintro ⟨d,r⟩
  funext s
  rw [triple,Pi.zero_apply,constant_zero]
  intro x
  by_cases ij : s 0 = s 1
  · rw [discrepancy,ij,d,sub_self,zero_add]
  by_cases ik : s 0 = s 2
  · rw [discrepancy,← ik,d,sub_zero,r (s 0) (s 1),neg_add_cancel]
  by_cases jk : s 1 = s 2
  · rw [discrepancy,← jk,d,zero_sub,neg_add_cancel]
  have m := (mem_region s x.val).mp x.property
  have h : x.val ∈ (patch (s 0) : Set Point) ∩ patch (s 1) ∩ patch (s 2) :=
    ⟨⟨m 0,m 1⟩,m 2⟩
  rw [empty ij ik jk] at h
  exact h.elim

end Cohomology

end SHIGURE.Triangle
