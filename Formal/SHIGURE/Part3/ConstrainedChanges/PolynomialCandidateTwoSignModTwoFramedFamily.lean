import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedCoefficientLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare

/-! # A swap of generated words after nonflat reduction

## Implementation notes

The positive integer section has two chosen charts. Distinguish
its comparison by the translation even in characteristic two.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the syntax test of Theorem 8.6. A loop at the sole translation object tests whether a
restored comparison word remains nonidentity in characteristic two. -/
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

local notation "M" => recordedMatrixGroupoid index decl
local notation "arrow" => coefficientBaseArrow modTwo decl

/-- Theorem 8.6. Reduction modulo two preserves the nonidentity
comparison word of the example in Definition 8.5. -/
theorem twoSign_modTwo_framedFamily :
    letI := M
    ¬ Flat modTwo.left ∧ ((framedSyntaxFamily index).map (arrow).toLoc).toFunctor.map
      ((framedRestoration index decl).map (X := item) (Y := item) twoSignSwapMatrices) ≠ 𝟙 _ := by
  letI := M
  refine ⟨twoSign_modTwo_admits.1, ?_⟩
  have keep := framedSyntax_nonidentity index modTwo decl item twoSignSwapMatrices twoSignSwap_nonidentity
  intro e
  exact keep e

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
