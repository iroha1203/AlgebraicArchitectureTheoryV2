import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedMatrixCounit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedObject

/-! # Fixed matrices along the actual chart refinement

## Implementation notes

Start with the recorded chart matrices and use their counit
readout before changing the coefficient ring.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u}
    {P : I → PolynomialDiagramSpec k} {T U : Over (Spec (.of k))}
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)
    (i : I) (X : RecordedCandidate decl i)

local notation "C" => Sigma.fst X
local notation "A" => Subtype.val (MarkedAffineCandidate.evaluate C)
attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- In Theorem 8.6 the re-extracted matrix of every named fixed
identification follows the same chart ring homomorphism as the
scalar and inverse entries, including its inverse matrix. -/
theorem coefficientRecordedObject_fixed (j : (actualAffineTestCover (C).U f.left).I₀)
    (b : (P i).FixedBlock) (s : ((P i).fixedSignature b).SortType) :
    ((coefficientRecordedObject f decl i X).1.arrays j b).matrices s =
      Matrix.GeneralLinearGroup.map (chartEntryMap (actualAffineTestCover_chartMap (C).U f.left j))
        (((C).arrays (actualAffineTestCover_chartIndex (C).U f.left j) b).matrices s) := by
  let m := actualAffineTestCover_chartIndex (C).U f.left j
  let g := actualAffineTestCover_chartMap (C).U f.left j
  let V := actualAffineTestCover (C).U f.left
  have square := (A).coefficientSquareTest_fixedMatrix f b s (V.f j) ((C).U.f m) g
    (actualAffineTestCover_chartMap_comp (C).U f.left j) ((C).recordedTests m)
  rw [(C).recordedTests_fixedMatrix m b s] at square
  exact square

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
