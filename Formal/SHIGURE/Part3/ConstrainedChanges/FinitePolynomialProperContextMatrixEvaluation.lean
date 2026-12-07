import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextMatrixProbes
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextRetainedPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointConstantFixedCoordinate

/-! # The actual two-entry condition at the same proper modulo-four endpoints

The original equality and unit condition is tested on the forward entry
of the parameter matrix. The evaluation and its subset witness also
retain the inverse matrix entry of the same external identification.
-/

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
local instance FinitePolynomialProperContextMatrixEvaluationOriginalGroupoid :
    Groupoid (IndexedSemanticDiagram (P) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (P) (Q) (same) (T)

/-- The actual retained groupoid uses the same whole original context input. -/
local instance FinitePolynomialProperContextMatrixEvaluationRetainedGroupoid :
    Groupoid (IndexedSemanticDiagram (Pc) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (Pc) (Q) (same) (Tc)

/-- The previously authored translation category has one object. -/
local instance properMatrixIndexSubsingleton : Subsingleton I where
  allEq i j := congrArg Discrete.mk (Subsingleton.elim i.as j.as)

/-- The sole index endomorphism is its actual identity. -/
private theorem properMatrixIndexIdentity (i : I) (f : i ⟶ i) : f = 𝟙 i :=
  Subsingleton.elim _ _

/-- The original fixed block supplies this parameter name and all its vectors. -/
private def properOriginalFixedName : FixedNames finiteSpec (Q) rfl false :=
  ⟨⟨false, rfl⟩, false⟩

/-- The supported restriction preserves the same fixed parameter name. -/
private def properRetainedFixedName :
    FixedNames ((Pc) (Sigma.fst properMatrixRecord)) (Q) rfl false :=
  ⟨⟨false, rfl⟩, false⟩

/-- All original endpoint comparisons preserve the same two matrix entries. -/
private theorem properOriginalProbesInvariant
    {x y : EndpointFiber (F) ((F).obj properMatrixRecord)} (f : x ⟶ y) :
    fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source properMatrixRecord
        (K := ZMod 4) properOriginalProbes x =
      fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source properMatrixRecord
        (K := ZMod 4) properOriginalProbes y :=
  constantFixedEndpointTwoEntry_comparison finiteSpec (T) properMatrixIndexIdentity (ZMod 4)
    properMatrixEdge EndpointChoice.source properMatrixRecord properOriginalFixedName (0 : Fin 1) f

/-- Every actual retained endpoint comparison also preserves both entries. -/
private theorem properRetainedProbesInvariant
    {x y : EndpointFiber (Fc) ((Fc).obj ((ctx) properMatrixRecord))} (f : x ⟶ y) :
    fixedEndpointProbeValue (Tc) properMatrixEdge EndpointChoice.source ((ctx) properMatrixRecord)
        (K := ZMod 4) properRetainedProbes x =
      fixedEndpointProbeValue (Tc) properMatrixEdge EndpointChoice.source ((ctx) properMatrixRecord)
        (K := ZMod 4) properRetainedProbes y :=
  constantFixedEndpointTwoEntry_comparison ((Pc) (Sigma.fst properMatrixRecord)) (Tc)
    properMatrixIndexIdentity (ZMod 4) properMatrixEdge EndpointChoice.source
    ((ctx) properMatrixRecord) properRetainedFixedName (0 : Fin 1) f

/-- Test the same original equality and unit on the forward entry.
The subset still records the whole two-entry evaluation. -/
def properMatrixCondition : Set (Fin 2 → ZMod 4) :=
  (fun values _ => values (0 : Fin 2)) ⁻¹'
    PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)

/-- The actual evaluated source remembers the supported original representative. -/
abbrev properMatrixSourceEvaluation :=
  forgetEndpointRepresentative (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    properMatrixRecord ⋙ fixedEndpointProbeEvaluation (T) properMatrixEdge EndpointChoice.source
      properMatrixRecord (K := ZMod 4) properOriginalProbes properOriginalProbesInvariant

/-- The actual retained two-entry evaluation uses all retained comparisons. -/
abbrev properMatrixTargetEvaluation :=
  fixedEndpointProbeEvaluation (Tc) properMatrixEdge EndpointChoice.source
    ((ctx) properMatrixRecord) (K := ZMod 4) properRetainedProbes properRetainedProbesInvariant

/-- This restriction is the actual polynomial conditional map, with
the previous proper support and two actual intrinsic matrix coordinates. -/
abbrev properMatrixConditionalMap :=
  supportedEndpointContextRetainedConditionalMap (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A) properMatrixRecord properMatrixSupport (K := ZMod 4)
    properOriginalProbes properRetainedProbes properOriginalProbesInvariant properRetainedProbesInvariant
    properMatrixSlots properMatrixCondition

/-- Restore the proper restricted record and its two evaluated coordinates in the actual strict display. -/
abbrev properMatrixStrictMap :=
  supportedEndpointContextRetainedStrictMap (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A) properMatrixRecord properMatrixSupport (K := ZMod 4)
    properOriginalProbes properRetainedProbes properOriginalProbesInvariant properRetainedProbesInvariant
    properMatrixSlots properMatrixCondition

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
