import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextMatrixEvaluation

/-! # Values of the original identity and sign before and after proper restriction -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  PolynomialIndexedCoefficients ActualModelExamples
  FinitePolynomialConditionalAffine FinitePolynomialConditionalAffine.FullOriginalExamples

/-- The original rich diagram uses its singleton translation index. -/
private abbrev I := Discrete PUnit.{1}

local notation "P" => fun _ : I => finiteSpec
local notation "Q" => finiteSpec.shape
local notation "same" => fun _ : I => (rfl : finiteSpec.shape = finiteSpec.shape)
local notation "T" => constantOriginalDiagramIndex finiteSpec I
local notation "U" => fun _ : I => properU
local notation "trees" => fun _ : I => pathTrees
local notation "closed" => fun _ : I => proper_closed
local notation "srt" => fun _ : I => fixedSorts
local notation "tot" => fun _ : I => fixedTotals
local notation "qty" => fun _ : I => fixedQuantities
local notation "ext" => fun _ : I => extraSupport
local notation "unt" => fun _ : I => unitSupport
local notation "A" => properOriginalContextInput

local notation "Pc" => indexedDiagramContextSpecs (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "Tc" => indexedContextOriginalDiagramIndex (P) (Q) (same) (T) (U)
  (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
local notation "ctx" => indexedContextObject (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "F" => FinitePolynomialConditional.endpoint (R := ZMod 4) (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
local notation "Fc" => FinitePolynomialConditional.endpoint (R := ZMod 4) (Pc) (Q) (same) (Tc) properMatrixEdge EndpointChoice.source

/-- The original groupoid keeps all authored rich native comparisons. -/
local instance FinitePolynomialProperContextEvaluatedPullbackOriginalGroupoid :
    Groupoid (IndexedSemanticDiagram (P) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (P) (Q) (same) (T)

/-- The actual retained groupoid uses the same whole original context input. -/
local instance FinitePolynomialProperContextEvaluatedPullbackRetainedGroupoid :
    Groupoid (IndexedSemanticDiagram (Pc) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (Pc) (Q) (same) (Tc)

/-- The source evaluation reads the original forward coordinate of the same marked record. -/
theorem properMatrixForward_value (useSign : Bool) :
    (fun _ : Fin 1 => ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord useSign)).as
        (0 : Fin 2)) =
      properModFourMarkValue (properModFourIdentification useSign)
        (properModFourIdentification_base useSign) :=
  properMatrixOriginalForward_value useSign

/-- Proper restriction carries both authored coordinate values on the
same original record with either external identification. -/
theorem properMatrixRestriction_value (useSign : Bool) :
    ((properMatrixTargetEvaluation).obj ((properMatrixRestriction).obj
      (properMatrixMarkedRecord useSign))).as =
        ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord useSign)).as :=
  supportedEndpointContext_probeValue (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A) properMatrixRecord (K := ZMod 4)
    properOriginalProbes properRetainedProbes properMatrixSlots (properMatrixMarkedRecord useSign)


end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
