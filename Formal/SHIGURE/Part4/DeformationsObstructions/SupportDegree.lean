import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Weight

/-! # Two minima on residual polynomials (§12.6)

## Implementation notes

Taking the infimum over the coefficient support gives the minimum for a
nonzero residual and assigns infinity to zero. This keeps the lower-bound
criterion of Theorem 12.11 valid even on a chart where the residual vanishes
identically. The maximum total degree would miss the lowest nonzero term.
-/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommSemiring k] {σ : Type v}

/-- The least number of distinct parameters in a term with nonzero coefficient. -/
def minSupportSize (p : MvPolynomial σ k) : ℕ∞ :=
  p.support.inf fun m => (m.support.card : ℕ∞)

/-- At the origin, §12.6 measures the order by the least total degree.
The same coefficient formula makes sense over any commutative semiring. -/
def vanishingOrder (p : MvPolynomial σ k) : ℕ∞ :=
  p.support.inf fun m => (m.degree : ℕ∞)

/-- The support threshold in the proof of Theorem 12.11 tests every term. -/
theorem le_minSupportSize_iff (p : MvPolynomial σ k) (n : ℕ) :
    (n : ℕ∞) ≤ minSupportSize p ↔ ∀ m ∈ p.support, n ≤ m.support.card := by
  simp only [minSupportSize, Finset.le_inf_iff, ENat.coe_le_coe]

/-- The order threshold in §12.6 tests the degree of every surviving term. -/
theorem le_vanishingOrder_iff (p : MvPolynomial σ k) (n : ℕ) :
    (n : ℕ∞) ≤ vanishingOrder p ↔ ∀ m ∈ p.support, n ≤ m.degree := by
  simp only [vanishingOrder, Finset.le_inf_iff, ENat.coe_le_coe]

/-- Every variable in the support contributes at least one to the degree. -/
theorem minSupportSize_le_vanishingOrder (p : MvPolynomial σ k) :
    minSupportSize p ≤ vanishingOrder p := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  rw [le_minSupportSize_iff] at hn
  rw [le_vanishingOrder_iff]
  intro m hm
  apply (hn m hm).trans
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

/-- For a single nonzero term both minima come from the same exponent. -/
theorem orders_monomial (m : σ →₀ ℕ) {a : k} (ha : a ≠ 0) :
    minSupportSize (monomial m a) = m.support.card ∧
      vanishingOrder (monomial m a) = m.degree := by
  classical
  simp only [minSupportSize, vanishingOrder, support_monomial, if_neg ha,
    Finset.inf_singleton, and_self]

/-- Distinct exponents ensure both terms survive, including in characteristic two. -/
theorem support_two_monomials [DecidableEq σ] {m n : σ →₀ ℕ} (h : m ≠ n)
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (monomial m a + monomial n b).support = {m, n} := by
  ext i
  by_cases hi : i = m
  · subst i
    simp [mem_support_iff, coeff_add, h.symm, ha]
  by_cases hj : i = n
  · subst i
    simp [mem_support_iff, coeff_add, h, hb]
  simp [mem_support_iff, coeff_add, hi, Ne.symm hi, hj, Ne.symm hj]

/-- For two nonzero terms with distinct exponents the two minima are
computed independently, so they may be attained by different terms. -/
theorem orders_two_monomials {m n : σ →₀ ℕ} (h : m ≠ n) {a b : k}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    minSupportSize (monomial m a + monomial n b) =
        (m.support.card : ℕ∞) ⊓ (n.support.card : ℕ∞) ∧
      vanishingOrder (monomial m a + monomial n b) = (m.degree : ℕ∞) ⊓ (n.degree : ℕ∞) := by
  classical
  simp only [minSupportSize, vanishingOrder, support_two_monomials h ha hb,
    Finset.inf_insert, Finset.inf_singleton, and_self]

end SHIGURE.PartialChange
