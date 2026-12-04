import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.RingTheory.Ideal.Span

/-! # Finite coefficient supports for heterogeneous polynomial families

This helper supports the moving-coordinate finite-presentation theorem. Each
slot retains its own variable type; finite generation uses the coefficients
actually present in its polynomial, including constant coefficients.

## Implementation notes

A dependent finite family avoids an artificial common monomial universe.
Monomials themselves need not form a finite type: every polynomial has finite
support, and the coefficients outside that support already lie in every ideal.
-/

universe u v w

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {P : Type u} [CommRing P] {Slot : Type v} [Finite Slot]
  {V : Slot → Type w}

/-- Finite union of the actual nonzero coefficient sets, used by the moving
finite-presentation proof without any residual-degree assumption. -/
def finitePolynomialCoefficients (p : ∀ s, MvPolynomial (V s) P) : Finset P := by
  classical
  letI := Fintype.ofFinite Slot
  exact Finset.univ.biUnion fun s => (p s).coeffs

/-- Coefficient-set membership remembers the original dependent polynomial
slot; this is the destructor for `finitePolynomialCoefficients`. -/
theorem mem_finitePolynomialCoefficients (p : ∀ s, MvPolynomial (V s) P) (c : P) :
    c ∈ finitePolynomialCoefficients p ↔ ∃ s, c ∈ (p s).coeffs := by
  classical
  simp only [finitePolynomialCoefficients, Finset.mem_biUnion,
    Finset.mem_univ, true_and]

/-- Every coefficient lies in the span of the finite union; a coefficient
outside polynomial support contributes zero, without truncating its index. -/
theorem coeff_mem_span_finitePolynomialCoefficients
    (p : ∀ s, MvPolynomial (V s) P) (s : Slot) (ν : V s →₀ ℕ) :
    coeff ν (p s) ∈ Ideal.span (finitePolynomialCoefficients p : Set P) := by
  classical
  by_cases h : coeff ν (p s) = 0
  · rw [h]
    exact Ideal.zero_mem _
  · exact Ideal.subset_span
      ((mem_finitePolynomialCoefficients p _).2 ⟨s, coeff_mem_coeffs ν h⟩)

/-- To contain the finite coefficient set it suffices to contain every actual
coefficient, with its own slot's monomial type. -/
theorem finitePolynomialCoefficients_subset
    (p : ∀ s, MvPolynomial (V s) P) (J : Ideal P)
    (h : ∀ s ν, coeff ν (p s) ∈ J) :
    (finitePolynomialCoefficients p : Set P) ⊆ J := by
  classical
  intro c hc
  obtain ⟨s, hc⟩ := (mem_finitePolynomialCoefficients p c).1 hc
  obtain ⟨ν, _, rfl⟩ := mem_coeffs_iff.mp hc
  exact h s ν

end SHIGURE.PolynomialRealizations
