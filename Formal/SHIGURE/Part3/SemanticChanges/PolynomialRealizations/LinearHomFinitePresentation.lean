import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearResidualIdeal
import Mathlib.Data.Finite.Sigma
import Mathlib.RingTheory.FinitePresentation

/-! # Finite presentation of the natural linear Hom coordinate ring

For theorem 7.8, finite source total and quantity families give finitely many
universal residual polynomials. Their nonzero coefficients generate the actual
residual ideal. Finite source sorts then make the universal matrix variable
type finite, so the quotient is finitely presented over the arbitrary base ring.

## Implementation notes

The generators are a finite union of coefficient supports, retaining each
primitive's own input-coordinate type. This avoids imposing a degree bound or
replacing the heterogeneous monomial indices by a finite ambient index type.
Coefficients outside a polynomial's support are zero and already belong to the
generated ideal. No finiteness of target primitives or either Law family enters
this construction.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁) (A : NaturalModel R T₀ m) (B : NaturalModel R T₁ n)
  (fixed : Set T₀.signature.SortType)
  (ranks : ∀ s ∈ fixed, n (i.onSort s) = m s)
  [Finite T₀.signature.Total] [Finite T₀.signature.Quantity]

/-- The finite primitive hypothesis in theorem 7.8 yields this explicit set of
nonzero coefficients of the actual universal preservation residuals. -/
def linearHomFiniteGenerators : Finset (UniversalMatrixRing R i.onSort m n fixed) := by
  classical
  letI := Fintype.ofFinite T₀.signature.Total
  letI := Fintype.ofFinite T₀.signature.Quantity
  exact
    (Finset.univ.biUnion fun f : T₀.signature.Total =>
      Finset.univ.biUnion fun j =>
        (universalTotalLinearResidual i A B fixed ranks f j).coeffs) ∪
    (Finset.univ.biUnion fun q : T₀.signature.Quantity =>
      Finset.univ.biUnion fun j =>
        (universalQuantityLinearResidual i A B fixed ranks q j).coeffs)

/-- Membership in the explicit generators identifies the original primitive
and output coordinate, without identifying different input-coordinate types. -/
theorem mem_linearHomFiniteGenerators
    (c : UniversalMatrixRing R i.onSort m n fixed) :
    c ∈ linearHomFiniteGenerators i A B fixed ranks ↔
      (∃ f j, c ∈ (universalTotalLinearResidual i A B fixed ranks f j).coeffs) ∨
      (∃ q j, c ∈ (universalQuantityLinearResidual i A B fixed ranks q j).coeffs) := by
  classical
  simp only [linearHomFiniteGenerators, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]

/-- The theorem 7.8 residual ideal equals the span of the finite coefficient
set. The full monomial-index family remains the defining family of the ideal. -/
theorem linearHomResidualIdeal_eq_span_finiteGenerators :
    linearHomResidualIdeal i A B fixed ranks =
      Ideal.span (linearHomFiniteGenerators i A B fixed ranks :
        Set (UniversalMatrixRing R i.onSort m n fixed)) := by
  classical
  apply le_antisymm
  · rw [linearHomResidualIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    cases v with
    | inl v =>
        rcases v with ⟨f, j, d⟩
        change coeff d (universalTotalLinearResidual i A B fixed ranks f j) ∈ _
        by_cases h : coeff d (universalTotalLinearResidual i A B fixed ranks f j) = 0
        · rw [h]
          exact Ideal.zero_mem _
        · apply Ideal.subset_span
          exact (mem_linearHomFiniteGenerators i A B fixed ranks _).2
            (Or.inl ⟨f, j, coeff_mem_coeffs d h⟩)
    | inr v =>
        rcases v with ⟨q, j, d⟩
        change coeff d (universalQuantityLinearResidual i A B fixed ranks q j) ∈ _
        by_cases h : coeff d (universalQuantityLinearResidual i A B fixed ranks q j) = 0
        · rw [h]
          exact Ideal.zero_mem _
        · apply Ideal.subset_span
          exact (mem_linearHomFiniteGenerators i A B fixed ranks _).2
            (Or.inr ⟨q, j, coeff_mem_coeffs d h⟩)
  · apply Ideal.span_le.mpr
    intro c hc
    rcases (mem_linearHomFiniteGenerators i A B fixed ranks c).1 hc with ht | hq
    · obtain ⟨f, j, hc⟩ := ht
      obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hc
      exact Ideal.subset_span ⟨.inl ⟨f, j, d⟩, rfl⟩
    · obtain ⟨q, j, hc⟩ := hq
      obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hc
      exact Ideal.subset_span ⟨.inr ⟨q, j, d⟩, rfl⟩

/-- The finite source primitive families in theorem 7.8 suffice for finite
generation; source-sort finiteness is needed only for the ambient polynomial ring. -/
theorem linearHomResidualIdeal_fg :
    (linearHomResidualIdeal i A B fixed ranks).FG :=
  ⟨linearHomFiniteGenerators i A B fixed ranks,
    (linearHomResidualIdeal_eq_span_finiteGenerators i A B fixed ranks).symm⟩

/-- Theorem 7.8 finite presentation over an arbitrary commutative base ring,
using finite source sorts and finite source total and quantity families. -/
theorem linearHomCoordinateRing_finitePresentation [Finite T₀.signature.SortType] :
    Algebra.FinitePresentation R (LinearHomCoordinateRing i A B fixed ranks) := by
  letI : Algebra.FinitePresentation R (UniversalMatrixRing R i.onSort m n fixed) :=
    inferInstance
  exact Algebra.FinitePresentation.quotient (linearHomResidualIdeal_fg i A B fixed ranks)

end SHIGURE.PolynomialRealizations
