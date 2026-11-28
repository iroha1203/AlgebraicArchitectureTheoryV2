import Formal.SHIGURE.Part2.Copying.Coalgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Idempotents

/-! # A common partition for finitely many copying rows

The common refinement used by structural Law transport is constructed from the
coefficients of the given copying rows. No choice of a nonzero coefficient is
needed, so the construction also applies to the zero ring and empty supports.

Implementation notes: a tuple of support elements records the separate target
types of the slots. Its weight is their coefficient product. This dependent
finite product avoids choosing an enumeration or a common target carrier.
-/

noncomputable section

namespace SHIGURE.StackQuantities.CopyingTuplePartition

open scoped BigOperators Classical

variable {R I : Type*} [CommRing R] [Fintype I] {Y : I → Type*}

/-- The finite common refinement index for a family of copying rows. -/
abbrev Index (r : ∀ i, Y i →₀ R) := ∀ i, (r i).support

/-- The weight of a common-refinement tuple, with one coefficient per slot. -/
def weight (r : ∀ i, Y i →₀ R) (j : Index r) : R :=
  ∏ i, r i (j i).val

/-- Coefficient products give the complete orthogonal partition required by
structural Law transport; the only equations supplied are the copying rows. -/
theorem complete_orthogonal_idempotents (r : ∀ i, Y i →₀ R)
    (h : ∀ i, Copying.IsCopyRow (r i)) :
    CompleteOrthogonalIdempotents (weight r) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    change (∏ i, r i (j i).val) * (∏ i, r i (j i).val) = _
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (h i).1 (j i).val)
  · intro j k hjk
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hjk
    change (∏ i, r i (j i).val) * (∏ i, r i (k i).val) = 0
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      ((h i).2.1 (fun heq => hi (Subtype.ext heq)))
  · change (∑ j : ∀ i, (r i).support, ∏ i, r i (j i).val) = 1
    rw [← Fintype.prod_sum (fun i (y : (r i).support) => r i y.val)]
    have hs (i : I) : (∑ y : (r i).support, r i y.val) = 1 := by
      simpa only [Finset.sum_coe_sort, Finsupp.sum] using (h i).2.2
    simp only [hs, Finset.prod_const_one]

/-- On a common-refinement piece, each copying row is the selected basis state.
This is the coefficient calculation used to transport a structural Law. -/
theorem weight_smul_row (r : ∀ i, Y i →₀ R)
    (h : ∀ i, Copying.IsCopyRow (r i)) (j : Index r) (i : I) :
    weight r j • r i = weight r j • Finsupp.single (j i).val 1 := by
  classical
  have hw : weight r j = (∏ b ∈ Finset.univ.erase i, r b (j b).val) *
      r i (j i).val :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  ext y
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [hw, mul_assoc, mul_assoc]
  congr 1
  by_cases hy : (j i).val = y
  · subst y
    simpa only [Finsupp.single_eq_same, mul_one] using (h i).1 (j i).val
  · rw [Finsupp.single_eq_of_ne (Ne.symm hy), mul_zero]
    exact (h i).2.1 hy

end SHIGURE.StackQuantities.CopyingTuplePartition
