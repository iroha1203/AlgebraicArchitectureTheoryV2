import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearHomCoordinatePoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.DegenerateModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LinearPrimitiveBasicExamples

/-! # Full point recovery with zero ranks and infinitely many primitives

The same quotient and semantic correspondence applies to the actual theory
with countably many total and quantity symbols. Rank zero makes its residual
ideal zero, without requiring either primitive family to be finite. The base
ring may itself be the zero ring. Empty sorts also instantiate the full API.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.LinearHomDegenerateExamples

open DegenerateModelExamples

/-- There are no shared conditions in the zero-rank infinite-primitive fixture. -/
def fixedSorts : Set zeroRankTheory.signature.SortType := ∅

/-- Theorem 7.8 degenerate fixture. Constant zero ranks satisfy the shared rank condition for the
identity translation with an empty fixed set. -/
def fixedRanks : ∀ s ∈ fixedSorts,
    (fun _ : zeroRankTheory.signature.SortType => 0)
      ((Interpretation.identity zeroRankTheory).onSort s) = 0 := fun _ _ => rfl

/-- This concrete theory really has an infinite primitive family. -/
theorem infinite_total_symbols : Infinite zeroRankTheory.signature.Total := by
  change Infinite ℕ
  infer_instance

/-- Theorem 7.8 degenerate check. Natural numbers index the quantities even though rank zero leaves
no output coordinates for their residuals. -/
theorem infinite_quantity_symbols : Infinite zeroRankTheory.signature.Quantity := by
  change Infinite ℕ
  infer_instance

/-- No row of a zero-rank matrix supplies an indeterminate. -/
theorem variable_isEmpty :
    IsEmpty (UniversalMatrixVariable (Interpretation.identity zeroRankTheory).onSort
      (fun _ => 0) (fun _ => 0) fixedSorts) := ⟨fun v => Fin.elim0 v.2.1⟩

/-- Every residual coefficient family has empty output indices, even with infinite symbols. -/
theorem residualIdeal_eq_bot (R : Type) [CommRing R] :
    linearHomResidualIdeal (Interpretation.identity zeroRankTheory)
      (zeroRankModel R) (zeroRankModel R) fixedSorts fixedRanks = ⊥ := by
  apply le_antisymm _ bot_le
  rw [linearHomResidualIdeal, Ideal.span_le]
  rintro _ ⟨v, rfl⟩
  cases v with
  | inl v => exact Fin.elim0 v.2.1
  | inr v => exact Fin.elim0 v.2.1

/-- Actual identity on every S-algebra gives a quotient point through the full inverse. -/
def quotientPoint (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    LinearHomCoordinateRing (Interpretation.identity zeroRankTheory)
      (zeroRankModel R) (zeroRankModel R) fixedSorts fixedRanks →ₐ[R] S :=
  (linearHomPointEquiv (Interpretation.identity zeroRankTheory) (zeroRankModel R)
    (zeroRankModel R) fixedSorts fixedRanks S).symm
    ⟨⟨identityLinearStateFamily S _, identityLinearStateFamily_preserves S
      ((zeroRankModel R).baseChange (algebraMap R S))⟩,
      fun _ _ _ _ hs => False.elim hs⟩

/-- Full recovery, rather than a chosen subset of points, proves uniqueness of all quotient points. -/
theorem quotientPoint_unique (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (f : LinearHomCoordinateRing (Interpretation.identity zeroRankTheory)
      (zeroRankModel R) (zeroRankModel R) fixedSorts fixedRanks →ₐ[R] S) :
    f = quotientPoint R S := by
  apply (linearHomPointEquiv (Interpretation.identity zeroRankTheory) (zeroRankModel R)
    (zeroRankModel R) fixedSorts fixedRanks S).injective
  apply Subtype.ext
  apply Subtype.ext
  apply NaturalLinearStateFamily.ext
  intro T inst alg s x
  funext j
  exact Fin.elim0 j

/-- The full quotient-point construction remains inhabited over a zero coefficient ring. -/
def zeroRingPoint :
    LinearHomCoordinateRing (Interpretation.identity zeroRankTheory)
      (zeroRankModel (ZMod 1)) (zeroRankModel (ZMod 1)) fixedSorts fixedRanks →ₐ[ZMod 1] ZMod 1 :=
  quotientPoint (ZMod 1) (ZMod 1)

/-- Empty sorts have an empty family of rank identifications. -/
def emptyRanks : ∀ s ∈ (∅ : Set emptySortTheory.signature.SortType),
    (fun s : emptySortTheory.signature.SortType => (nomatch s : ℕ))
      ((Interpretation.identity emptySortTheory).onSort s) =
        (fun s : emptySortTheory.signature.SortType => (nomatch s : ℕ)) s := fun s => nomatch s

/-- Empty sorts instantiate the same all-point equivalence, without a nonempty-sort hypothesis. -/
def emptySortPointEquiv (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    (LinearHomCoordinateRing (Interpretation.identity emptySortTheory)
      (emptySortModel R) (emptySortModel R) ∅ emptyRanks →ₐ[R] S) ≃
      LinearHomSemanticPoint (Interpretation.identity emptySortTheory)
        (emptySortModel R) (emptySortModel R) ∅ emptyRanks S :=
  linearHomPointEquiv _ _ _ _ _ _

end SHIGURE.PolynomialRealizations.LinearHomDegenerateExamples
