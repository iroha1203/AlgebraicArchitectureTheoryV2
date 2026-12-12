import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartEntryMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedObject

/-! # Coefficients of the re-extracted candidate

## Implementation notes

Use the stored raw data of the chart at both ends. Passing through
the counit test permits the two covers to be different.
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
local notation "law" => Subtype.property (MarkedAffineCandidate.evaluate C)

/-- At every member of the refined inverse image in Theorem 8.6 the
new arrays have exactly the transported coordinates of the original
recorded chart, over its actual ring map. -/
theorem coefficientRecordedObject_entry (j : (actualAffineTestCover (C).U f.left).I₀)
    (l : (P i).Coordinate) :
    (((coefficientRecordedObject f decl i X).1.D.core j).data.coordinates l) =
      chartEntryMap (actualAffineTestCover_chartMap (C).U f.left j)
        (((C).D.core (actualAffineTestCover_chartIndex (C).U f.left j)).data.coordinates l) := by
  let m := actualAffineTestCover_chartIndex (C).U f.left j
  let g := actualAffineTestCover_chartMap (C).U f.left j
  let V := actualAffineTestCover (C).U f.left
  let B := (A).pullback f
  let tests := (A).changedTests f (C).U (C).recordedTests
  have data := B.originalExplicitAtlas_data ((A).pullbackOriginalRelations f law) V tests j
  have square := (A).coefficientSquareTest_data f (V.f j) ((C).U.f m) g
    (actualAffineTestCover_chartMap_comp (C).U f.left j) ((C).recordedTests m)
  have entry := (A).pulledOriginalTest_entry ((C).recordedTests m) g l
  rw [(C).recordedTests_data m] at entry
  have sameData : ((coefficientRecordedObject f decl i X).1.D.core j).data =
      OriginalAffineTest.readout A ((A).pulledOriginalTest ((C).recordedTests m) g) :=
    data.trans square
  rw [sameData]
  exact entry

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
