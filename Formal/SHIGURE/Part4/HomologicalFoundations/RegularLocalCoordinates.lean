import Formal.SHIGURE.Part4.HomologicalFoundations.RationalHeight

/-! # Equations generating a rational point (Lemma C.2) -/

noncomputable section
namespace SHIGURE.RationalPoint
open MvPolynomial
variable {k ι : Type*} [Field k] (x : ι → k)

/-- A rational point is cut out by the coordinate differences.
Reduction modulo these equations agrees with evaluation on every polynomial. -/
theorem point_span :
    Ideal.span (Set.range fun i => (X i - C (x i) : MvPolynomial ι k)) = pointIdeal x := by
  let I := Ideal.span (Set.range fun i => (X i - C (x i) : MvPolynomial ι k))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval x (X i - C (x i)) = 0
    simp
  · have h : (Ideal.Quotient.mkₐ k I) = (Algebra.ofId k (MvPolynomial ι k ⧸ I)).comp
        (aeval x) := by
      apply algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X]
      change Ideal.Quotient.mk I (X i) = Ideal.Quotient.mk I (C (x i))
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_range_self i)
    intro p hp
    change aeval x p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ k I) p = 0
    rw [h, AlgHom.comp_apply, hp, map_zero]

end SHIGURE.RationalPoint
