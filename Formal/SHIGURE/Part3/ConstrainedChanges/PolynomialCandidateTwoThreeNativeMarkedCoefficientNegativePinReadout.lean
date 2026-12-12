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

local instance readoutFixedRelEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Rel :=
  diagramFixedRelEmpty b

local instance readoutFixedPartialEmpty (b : markedSpec.FixedBlock) :
    IsEmpty (markedSpec.fixedSignature b).emptyTheory.signature.Partial :=
  diagramFixedPartialEmpty b

private abbrev originalPulled := markedDiagram.pullback chartMap
private abbrev changedPulled := changed.pullback chartMap

/-- The rank-one source of either prescribed positive fixed column. -/
abbrev selectedRank := (freeRankIso chartBase.left (markedSpec.fixedRanks .positive ()).symm).hom

private abbrev fixedFrame :=
  (originalFixedFrame (P := markedSpec) (T := chartBase) .positive ()).hom

/-- The actual original value after the D(3) coefficient change. -/
abbrev originalFixedColumn :=
  fixedFrame ≫ ((originalPulled.fixedMark .positive).onSort ()).hom

/-- The value of the replacement mark after the D(3) coefficient change. -/
abbrev changedFixedColumn :=
  fixedFrame ≫ ((changedPulled.fixedMark .positive).onSort ()).hom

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
