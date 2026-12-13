import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalMarkedFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare

/-! # The faithful reading after nonflat reduction

## Implementation notes

Use the swap of the recorded matrix presentation. Its action on
the original marked object is still nonidentity in the coherent
coefficient family, even when reduced modulo two.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the faithfulness test of Theorem 8.6. The permutation at the unique object
distinguishes the swap after reduction even when the action on names is trivial. -/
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

local notation "G" => independentLawfulGroupoid index integral
local notation "M" => recordedMatrixGroupoid index decl

/-- In Theorem 8.6 the comparison read from the integral matrices
survives nonflat coefficient change. The translation of Definition
8.5 still distinguishes it from the identity on the same object. -/
theorem twoSign_modTwo_faithful :
    letI := G
    letI := M
    let m := ((recordedMatrixLocusEquivalence index decl).functor.map
      (show item ⟶ item from twoSignSwapMatrices)).hom
    ¬ Flat modTwo.left ∧
      (((originalReadingComparison index).app (Opposite.op special)).map
        (((originalMarkedFamily index).map modTwo.op.toLoc).toFunctor.map m)).1 ≠ 𝟙 star := by
  letI := G
  letI := M
  intro m
  refine ⟨twoSign_modTwo_admits.1, ?_⟩
  intro h
  exact twoSignLocus_swap_nonidentity ((originalChange_index index modTwo m).symm.trans h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
