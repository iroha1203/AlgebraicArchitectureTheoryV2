import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingResidualIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveReadout
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFinitePresentationSupport
import Mathlib.RingTheory.FinitePresentation

/-! # Finite presentation of the full moving coordinate ring

Finite source primitive families and finite Law families provide finitely
many actual residual polynomials. The closed source inclusion derives the
necessary finiteness of the common fixed primitives. Finite source sorts then
and finite target primitive families make the ambient variable type finite,
giving algebraic finite presentation.

## Implementation notes

The finite slots omit only monomial indices. Their polynomial variable types
retain the original input contexts in all eight residual families. The finite
generators use actual coefficient supports, so the fixed data and translated
residuals require no uniform degree estimate.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

/-- The bounded endpoint arrays and variable H entries are finite under the
finite signature hypotheses of the moving finite-presentation theorem. -/
instance movingPrimitiveVariable_finite {T₀ T₁ : Theory.{u}}
    [Finite T₀.signature.SortType] [Finite T₀.signature.Total]
    [Finite T₀.signature.Quantity] [Finite T₁.signature.Total]
    [Finite T₁.signature.Quantity] (i : Interpretation T₀ T₁)
    (m : T₀.signature.SortType → ℕ) (n : T₁.signature.SortType → ℕ)
    (d₀ : PrimitiveDegreeBounds T₀.signature) (d₁ : PrimitiveDegreeBounds T₁.signature)
    (fixed : Set T₀.signature.SortType) :
    Finite (MovingPrimitiveVariable i m n d₀ d₁ fixed) := by
  change Finite (BoundedPrimitiveCoefficientIndex m d₀ ⊕
    (BoundedPrimitiveCoefficientIndex n d₁ ⊕ UniversalMatrixVariable i.onSort m n fixed))
  infer_instance

/-- An equation slot keeps its own equation and scalar output coordinate;
monomials will be read from that equation's actual polynomial. -/
private abbrev EquationResidualSlot {sig : Signature.{u}} {I : Type u}
    (rank : sig.SortType → ℕ) (E : I → ActualPolynomialEquation sig) :=
  Σ a : I, Fin (rank (E a).result)

/-- A total-operation slot keeps its primitive and its scalar output. -/
private abbrev TotalResidualSlot {sig : Signature.{u}} (rank : sig.SortType → ℕ) :=
  Σ f : sig.Total, Fin (rank (sig.totalArity f).output)

/-- A quantity slot keeps its primitive and its scalar output. -/
private abbrev QuantityResidualSlot {sig : Signature.{u}} (rank : sig.SortType → ℕ) :=
  Σ q : sig.Quantity, Fin (rank (sig.quantityArity q).output)

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)

/-- The eight actual residual families, retaining each output slot and
omitting only monomial indices from the full defining family. -/
private abbrev MovingResidualSlot :=
  EquationResidualSlot m E₀ ⊕ (EquationResidualSlot n E₁ ⊕
    ((TotalResidualSlot (fun s => n (i.onSort s)) ⊕
      QuantityResidualSlot (fun s => n (i.onSort s))) ⊕
      ((TotalResidualSlot ρ ⊕ QuantityResidualSlot ρ) ⊕
        (TotalResidualSlot ρ ⊕ QuantityResidualSlot ρ))))

/-- Each residual slot retains exactly its original input-coordinate type. -/
private def movingResidualVariables :
    MovingResidualSlot E₀ E₁ (i := i) (m := m) (n := n) (ρ := ρ) → Type u
  | .inl ⟨a, _⟩ => InputCoordinate m (E₀ a).context
  | .inr (.inl ⟨a, _⟩) => InputCoordinate n (E₁ a).context
  | .inr (.inr (.inl (.inl ⟨f, _⟩))) => InputCoordinate m (sig₀.totalArity f).inputs
  | .inr (.inr (.inl (.inr ⟨q, _⟩))) => InputCoordinate m (sig₀.quantityArity q).inputs
  | .inr (.inr (.inr (.inl (.inl ⟨f, _⟩)))) => InputCoordinate ρ (K.totalArity f).inputs
  | .inr (.inr (.inr (.inl (.inr ⟨q, _⟩)))) => InputCoordinate ρ (K.quantityArity q).inputs
  | .inr (.inr (.inr (.inr (.inl ⟨f, _⟩)))) => InputCoordinate ρ (K.totalArity f).inputs
  | .inr (.inr (.inr (.inr (.inr ⟨q, _⟩)))) => InputCoordinate ρ (K.quantityArity q).inputs

/-- The original residual polynomials, before taking any coefficient; their
heterogeneous contexts and the fixed-data polynomials are preserved. -/
private def movingResidualPolynomial :
    ∀ s : MovingResidualSlot E₀ E₁ (i := i) (m := m) (n := n) (ρ := ρ),
      MvPolynomial (movingResidualVariables E₀ E₁ (i := i) (m := m) (n := n) (ρ := ρ) s)
        (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
  | .inl ⟨a, j⟩ => (E₀ a).residual (movingUniversalSource (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D) j
  | .inr (.inl ⟨a, j⟩) => (E₁ a).residual (movingUniversalTarget (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D) j
  | .inr (.inr (.inl (.inl ⟨f, j⟩))) => totalStructureLinearResidual
      (R := MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
      (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (m := m) (n := n) i
      (movingUniversalSource (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D) (movingUniversalTarget (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D)
      (movingUniversalMatrix (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D) f j
  | .inr (.inr (.inl (.inr ⟨q, j⟩))) => quantityStructureLinearResidual
      (R := MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
      (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (m := m) (n := n) i
      (movingUniversalSource (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D) (movingUniversalTarget (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D)
      (movingUniversalMatrix (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D) q j
  | .inr (.inr (.inr (.inl (.inl ⟨f, j⟩)))) =>
      fixedTotalResidual
        (R := MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
        (S := K) (T := sig₀) (rank := m) (fixedRank := ρ)
        D.sourceNames.val D.sourceRanks (movingUniversalSource (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D)
        (D.data.baseChange (algebraMap R _)) f j
  | .inr (.inr (.inr (.inl (.inr ⟨q, j⟩)))) =>
      fixedQuantityResidual
        (R := MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
        (S := K) (T := sig₀) (rank := m) (fixedRank := ρ)
        D.sourceNames.val D.sourceRanks (movingUniversalSource (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D)
        (D.data.baseChange (algebraMap R _)) q j
  | .inr (.inr (.inr (.inr (.inl ⟨f, j⟩)))) =>
      fixedTotalResidual
        (R := MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
        (S := K) (T := sig₁) (rank := n) (fixedRank := ρ)
        D.targetNames.val D.targetRanks (movingUniversalTarget (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D)
        (D.data.baseChange (algebraMap R _)) f j
  | .inr (.inr (.inr (.inr (.inr ⟨q, j⟩)))) =>
      fixedQuantityResidual
        (R := MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)
        (S := K) (T := sig₁) (rank := n) (fixedRank := ρ)
        D.targetNames.val D.targetRanks (movingUniversalTarget (R := R)
        (T₀ := equationTheory E₀) (T₁ := equationTheory E₁) (i := i)
        (m := m) (n := n) d₀ d₁ D)
        (D.data.baseChange (algebraMap R _)) q j

variable [Finite sig₀.Total] [Finite sig₀.Quantity] [Finite I₀] [Finite I₁]

/-- The finite generators are the union of the coefficient supports of all
eight residual families; finiteness of the fixed vocabulary is derived. -/
def movingFiniteGenerators : Finset (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts) := by
  letI : Finite K.Total :=
    Finite.of_injective D.sourceNames.val.onTotal D.sourceNames.property.2.1
  letI : Finite K.Quantity :=
    Finite.of_injective D.sourceNames.val.onQuantity D.sourceNames.property.2.2.2.2
  exact finitePolynomialCoefficients (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D)

/-- The original full ideal equals the span of the finite coefficient supports.
Both inclusions use the original Law, preservation, and fixed-data generators. -/
theorem movingChangeIdeal_eq_span_finiteGenerators :
    movingChangeIdeal E₀ E₁ d₀ d₁ D =
      Ideal.span (movingFiniteGenerators E₀ E₁ d₀ d₁ D :
        Set (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts)) := by
  classical
  letI : Finite K.Total :=
    Finite.of_injective D.sourceNames.val.onTotal D.sourceNames.property.2.1
  letI : Finite K.Quantity :=
    Finite.of_injective D.sourceNames.val.onQuantity D.sourceNames.property.2.2.2.2
  apply le_antisymm
  · rw [movingChangeIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rcases v with v | v | (v | v) | (v | v) | (v | v)
    all_goals rcases v with ⟨a, j, ν⟩
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inl ⟨a, j⟩) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inl ⟨a, j⟩)) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inr (.inl (.inl ⟨a, j⟩)))) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inr (.inl (.inr ⟨a, j⟩)))) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inr (.inr (.inl (.inl ⟨a, j⟩))))) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inr (.inr (.inl (.inr ⟨a, j⟩))))) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inr (.inr (.inr (.inl ⟨a, j⟩))))) ν
    · exact coeff_mem_span_finitePolynomialCoefficients
        (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D) (.inr (.inr (.inr (.inr (.inr ⟨a, j⟩))))) ν
  · apply Ideal.span_le.mpr
    apply finitePolynomialCoefficients_subset (movingResidualPolynomial E₀ E₁ (R := R) (i := i)
          (m := m) (n := n) (ρ := ρ) d₀ d₁ D)
    intro s ν
    rcases s with s | s | (s | s) | (s | s) | (s | s)
    all_goals rcases s with ⟨a, j⟩
    · exact Ideal.subset_span ⟨.inl ⟨a, j, ν⟩, rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inl ⟨a, j, ν⟩), rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inr (.inl (.inl ⟨a, j, ν⟩))), rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inr (.inl (.inr ⟨a, j, ν⟩))), rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inr (.inr (.inl (.inl ⟨a, j, ν⟩)))), rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inr (.inr (.inl (.inr ⟨a, j, ν⟩)))), rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inr (.inr (.inr (.inl ⟨a, j, ν⟩)))), rfl⟩
    · exact Ideal.subset_span ⟨.inr (.inr (.inr (.inr (.inr ⟨a, j, ν⟩)))), rfl⟩

/-- The finite signatures and Law families yield finite generation of the
full moving ideal over the arbitrary commutative base ring. -/
theorem movingChangeIdeal_fg : (movingChangeIdeal E₀ E₁ d₀ d₁ D).FG :=
  ⟨movingFiniteGenerators E₀ E₁ d₀ d₁ D,
    (movingChangeIdeal_eq_span_finiteGenerators E₀ E₁ d₀ d₁ D).symm⟩

/-- Finite source sorts and target primitive families make the ambient
variables finite; the explicit finite relations then give finite presentation
of the actual moving coordinate ring. -/
theorem movingCoordinateRing_finitePresentation [Finite sig₀.SortType]
    [Finite sig₁.Total] [Finite sig₁.Quantity] :
    Algebra.FinitePresentation R (MovingCoordinateRing E₀ E₁ d₀ d₁ D) := by
  letI : Algebra.FinitePresentation R
      (MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts) := inferInstance
  exact Algebra.FinitePresentation.quotient (movingChangeIdeal_fg E₀ E₁ d₀ d₁ D)

end SHIGURE.PolynomialRealizations
