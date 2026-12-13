import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramCoefficientContextExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignMatrixRecovery

/-! # The integer example over the characteristic-two point

## Implementation notes

The chosen map kills the integer two. Check the actual pullback
of the independent point and the comparison on the full locus.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the naturality square of Theorem 8.6. Placing the swap over one translation object
aligns the integral and reduced comparisons. -/
private abbrev star : Index := SingleObj.star _
/-- The same nonlinear theory and named data are used in Definition 8.5. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- The positive locus of Definition 8.5 is imposed on both charts. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- Use the actual D(2) and D(3) arrays from Theorem 8.6. -/
private abbrev item : Σ i, RecordedCandidate decl i := ⟨star, twoSignRecorded⟩

open PrimitiveDiagramCoefficientContextExamples

/-- The test scheme for the nonflat coefficient change in Theorem 8.6. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction

/-- The given reduction of the integer model of Definition 8.5. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

/-- For the example of Theorem 8.6 the affine flatness criterion
reduces the test to the original integer module obstruction. -/
private theorem modTwo_not_flat : ¬ Flat modTwo.left := by
  intro h
  have flatRing : (Int.castRingHom (ZMod 2)).Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp h
  exact reduction_not_flat ((RingHom.flat_algebraMap_iff).mp flatRing)

local notation "source" => independentLawfulGroupoid index integral
local notation "target" => independentLawfulGroupoid index special
local notation "M" => recordedMatrixGroupoid index decl
local notation "pulled" => (fun i => IndependentMarkedDiagram.OriginalExtraCoordinates.pullback modTwo (decl i))
local notation "N" => recordedMatrixGroupoid index pulled

/-- The extra condition of Definition 8.5 survives coefficient change
even at the nonflat characteristic-two point of Theorem 8.6. -/
theorem twoSign_modTwo_admits :
    (¬ Flat modTwo.left) ∧ (twoSignDiagram.pullback modTwo).admitsMarkedAtlas
      ((twoSignDeclaration false).pullback modTwo) :=
  ⟨modTwo_not_flat, twoSignDiagram.admitsMarkedAtlas_pullback modTwo _ twoSign_admits⟩

/-- Naturality in Theorem 8.6 on the nonidentity translation, with
the actual re-extracted object over the characteristic-two point. -/
theorem twoSign_modTwo_square :
    letI := source
    letI := target
    letI := M
    letI := N
    let f : item ⟶ item := twoSignSwapMatrices
    let e := (coefficientRecordedSquare index modTwo decl).hom
    (coefficientRecordedArrow index modTwo decl item item twoSignSwapMatrices).1 ≠ 𝟙 star ∧
      (recordedMatrixLocusEquivalence index pulled).functor.map
          ((coefficientRecorded index modTwo decl).map f) ≫ e.app item =
        e.app item ≫ (coefficientLocus index modTwo decl).map
          ((recordedMatrixLocusEquivalence index decl).functor.map f) := by
  letI := source
  letI := target
  letI := M
  letI := N
  intro f e
  refine ⟨?_, e.naturality f⟩
  intro h
  exact twoSignSwap_nonidentity
    ((coefficientRecorded_index index modTwo decl item item twoSignSwapMatrices).symm.trans h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
