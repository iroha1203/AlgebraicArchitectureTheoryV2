import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientEvaluationLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare

/-! # A nonidentity matrix comparison after nonflat coefficient change

## Implementation notes

Apply the coherent matrix action and the actual evaluation
component. The translation distinguishes the arrow even when
the names cannot detect the swap.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the matrix family of Theorem 8.6. The swap at the unique object tests detection by
evaluation after nonflat coefficient transport. -/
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
/-- Prescribed values at the characteristic-two point of Theorem 8.6. -/
private abbrev base := (coefficientDeclarations (fun _ : Index => twoSignSpec)).elementsMk
  (Opposite.op special) (fun _ => IndependentMarkedDiagram.OriginalExtraCoordinates.pullback modTwo
    (twoSignDeclaration false))

/-- In the matrix pseudofunctor of Theorem 8.6 the integral swap
of Definition 8.5 is still distinct from the identity after nonflat
reduction and evaluation on the independent admitted locus. -/
theorem twoSign_modTwo_recordedFamily :
    letI := M
    let m := ((coefficientMatrixFamily index).map (arrow).toLoc).toFunctor.map
      (show item ⟶ item from twoSignSwapMatrices)
    ¬ Flat modTwo.left ∧
      ((coefficientEvaluation index).app base).map m ≠ 𝟙 _ := by
  letI := M
  intro m
  exact ⟨twoSign_modTwo_admits.1,
    coefficientEvaluation_nonidentity index modTwo decl item twoSignSwapMatrices twoSignSwap_nonidentity⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
