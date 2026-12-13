import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativePins

/-! # Original and replacement values of the same fixed name on D(3) -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL IndependentMarkedDiagram
open PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals PolynomialCandidateIndexedExecution
open PolynomialCandidateNativePins ActualModelExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- Recover the empty fixed relation types from the signed diagram for the D(3) pin readout of
Definition 8.5. -/
local instance readoutFixedRelEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Rel :=
  diagramFixedRelEmpty b

/-- Use the diagram's empty fixed partial signatures to read the Definition 8.5 marks as columns on
D(3). -/
local instance readoutFixedPartialEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Partial :=
  diagramFixedPartialEmpty b

/-- Localize the original signed diagram to compute the source pin of the Theorem 8.6 comparison
test. -/
private abbrev originalPulled := markedDiagram.pullback chartMap
/-- Localize the diagram with the negative replacement to compute the target pin at the same name in
Theorem 8.6. -/
private abbrev changedPulled := changed.pullback chartMap

/-- The rank-one source of either prescribed positive fixed column. -/
abbrev selectedRank := (freeRankIso chartBase.left (markedSpec.fixedRanks .positive ()).symm).hom

/-- The prescribed positive frame converts both localized fixed maps to columns for the Definition
8.5 pin readout. -/
private abbrev fixedFrame :=
  (originalFixedFrame (P := markedSpec) (T := chartBase) .positive ()).hom

/-- The actual original value after the D(3) coefficient change. -/
abbrev originalFixedColumn :=
  fixedFrame ≫ ((originalPulled.fixedMark .positive).onSort ()).hom

/-- The value of the replacement mark after the D(3) coefficient change. -/
abbrev changedFixedColumn :=
  fixedFrame ≫ ((changedPulled.fixedMark .positive).onSort ()).hom

/-- Use points from a free rank-one sheaf at the original vertex to compare both Definition 8.5
columns with their sort labels. -/
private abbrev columnPointType :=
  Points (Marked.freeModuleSheaf chartBase.left 1) (originalPulled.originalVertex ())

/-- The original selected name reads its rank-one column at the parameter sort. -/
theorem selectedSourcePin_readout :
    HEq selectedSourcePin (⟨SortName.parameter, selectedRank ≫ originalFixedColumn⟩ : columnPointType) :=
  HEq.rfl

/-- The selected name in the target reads the substituted column at that same sort. -/
theorem selectedTargetPin_readout :
    HEq selectedTargetPin (⟨SortName.parameter, selectedRank ≫ changedFixedColumn⟩ : columnPointType) :=
  HEq.rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative
