import Formal.SHIGURE.Part4.DeformationsObstructions.SupportChart

/-! # Coefficients on a partial chart (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

open scoped Classical
variable (S : Finset σ)

/-- Restriction keeps exactly the monomials supported in S. -/
theorem retain_monomial (d : σ →₀ ℕ) (a : k) :
    retain k S (monomial d a) = if d.support ⊆ S then monomial d a else 0 := by
  by_cases h : d.support ⊆ S
  · rw [if_pos h, monomial_eq, map_mul, Finsupp.prod, map_prod]
    refine congrArg₂ (· * ·) (algHom_C _ _) ?_
    apply Finset.prod_congr rfl
    intro i hi
    rw [map_pow, retain_of_mem S (h hi)]
  · obtain ⟨i, hi, ho⟩ := Finset.not_subset.mp h
    rw [if_neg h, monomial_eq, map_mul, Finsupp.prod, map_prod,
      Finset.prod_eq_zero hi, mul_zero]
    rw [map_pow, retain_of_notMem S ho, zero_pow (Finsupp.mem_support_iff.mp hi)]

/-- No two different surviving monomials can cancel on a partial chart. -/
theorem coeff_retain (p : MvPolynomial σ k) (d : σ →₀ ℕ) :
    coeff d (retain k S p) = if d.support ⊆ S then coeff d p else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [retain_monomial]
    by_cases h : e = d
    · subst e
      split <;> simp
    · split <;> simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, coeff_add]
    split <;> simp

/-- Vanishing is detected on the support of the polynomial, over any
commutative ring including a finite field. -/
theorem retain_zero_iff (p : MvPolynomial σ k) :
    retain k S p = 0 ↔ ∀ d ∈ p.support, ¬ d.support ⊆ S := by
  constructor
  · intro he d hd hs
    have h := coeff_retain S p d
    rw [he, coeff_zero, if_pos hs] at h
    exact (mem_support_iff.mp hd) h.symm
  · intro h
    ext d
    rw [coeff_retain, coeff_zero]
    split
    · exact notMem_support_iff.mp fun hd => h d hd ‹_›
    · rfl

end SHIGURE.PartialChange
