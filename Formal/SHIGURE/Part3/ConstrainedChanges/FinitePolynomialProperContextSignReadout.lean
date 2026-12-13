import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextSignFixture

/-! # The actual retained sign parameter of the original modulo-four record -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  ActualModelExamples FinitePolynomialConditionalAffine FinitePolynomialConditionalAffine.FullOriginalExamples

/-- Index for the marked example of Corollary 8.9. A single translation isolates the sign of the
endpoint identification when restricting the context over the integers modulo four. -/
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
local notation "E" => properMatrixRecord
local notation "Pc" => indexedDiagramContextSpecs (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "Tc" => indexedContextOriginalDiagramIndex (P) (Q) (same) (T) (U)
  (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
local notation "ctx" => indexedContextObject (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)

/-- The unit input to the retained parameter in the signed endpoint readout. -/
private def signContextParameter : PolynomialIndexedPoints.Points (ZMod 4)
    (totalAtShape ((Pc) (Sigma.fst E)) (Q) rfl ((ctx) E).2 false) :=
  ⟨⟨SortName.parameter, NaturalInterpretationContextExamples.sort_mem_properContext _⟩, fun _ => 1⟩

local notation "retainedAlpha" => fixedEndpointAlphaAtShape (Pc) (Q) (same) (Tc) properMatrixEdge
  EndpointChoice.source ((ctx) E) (properSignContextFunctor.obj properSignMarkedRecord)

/-- The external identification of the transported endpoint is the actual retained context isomorphism. -/
private theorem properSignContext_alpha :
    (retainedAlpha) = indexedContextExternalEndpointIso (P) (Q) (same) (T) (U) (trees) (closed)
      (srt) (tot) (qty) (ext) (unt) (A) (𝟙 (Sigma.fst E)) false diagramModFour diagramModFour
      (properModFourIdentification true) (properModFourIdentification_base true) := by
  let α := supportedEndpointContextAlpha (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A) E properSignMarkedRecord
  have hs := fixedEndpointAlphaAtShape_of_shape (Pc) (Q) (same) (Tc) properMatrixEdge
    EndpointChoice.source ((ctx) E) ((ctx) E) α
  refine hs.trans ?_
  let Base := {b : diagramTotalModel diagramModFour false ≅ diagramTotalModel diagramModFour false //
    b.hom.base = 𝟙 _}
  let restrict (b : Base) :=
    indexedContextExternalEndpointIso (P) (Q) (same) (T) (U) (trees) (closed)
      (srt) (tot) (qty) (ext) (unt) (A) (𝟙 (Sigma.fst E)) false diagramModFour diagramModFour
      b.val b.property
  let original : Base := ⟨fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge
    EndpointChoice.source E (properMatrixOriginalRecord true), properSignMarkedRecord.2.property⟩
  let sign : Base := ⟨properModFourIdentification true, properModFourIdentification_base true⟩
  change restrict original = restrict sign
  have hs' : original = sign := Subtype.ext (fixedEndpointAlphaAtShape_of_shape (P) (Q) (same) (T)
    properMatrixEdge EndpointChoice.source E E (properModFourIdentification true))
  exact congrArg restrict hs'

/-- The identification of the restriction of the original sign object gives
the retained parameter value of that same sign. It fails the original
parameter equation for the unit vector. -/
theorem properSignContext_identification_retained :
    properModFourParameterMark (indexedContextPointsForget (P) (Q) (same) (U) (trees) (closed)
      (srt) (tot) (qty) (ext) (unt) E (ZMod 4) false
      (PolynomialIndexedPoints.map (ZMod 4) (retainedAlpha).hom signContextParameter)) ∉
    PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4) := by
  rw [properSignContext_alpha]
  change properModFourMarkValue (properModFourIdentification true) (properModFourIdentification_base true) ∉ _
  exact properModFourMark_identity_and_sign.2

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
