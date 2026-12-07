import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextOriginalMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextQuotientSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFunctor

/-! # The actual external sign and its original comparison in the proper context -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  ActualModelExamples FinitePolynomialConditionalAffine FinitePolynomialConditionalAffine.FullOriginalExamples

/-- The discrete index with one original record for the signed endpoint example. -/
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

/-- Present the original whole rich record with its actual modulo-four sign
and the identity representative of its quotient-theory arrow. -/
def properSignMarkedRecord : MarkedIndexedEndpoint (P) (Q) (same) (T)
    properMatrixEdge EndpointChoice.source E := by
  refine ⟨properMatrixOriginalRecord true, ⟨𝟙 (Sigma.fst E), ?_⟩⟩
  have shape := fixedEndpointAlphaAtShape_of_shape (P) (Q) (same) (T) properMatrixEdge
    EndpointChoice.source E E (properModFourIdentification true)
  rw [show fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source E
    (properMatrixOriginalRecord true) = properModFourIdentification true from shape]
  exact (properModFourIdentification_base true).trans
    ((((T).theory.toTheoryIndex.theory false).map_id (Sigma.fst E)).symm)

/-- Use the original support in the actual endpoint restriction functor. -/
abbrev properSignContextFunctor :=
  supportedEndpointContextFunctor (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A) E properOriginalContext_quotientSupport

/-- The identity comparison of the original full endpoint fiber survives at
the original sign identification. -/
theorem properSignContext_identity_comparison :
    properSignContextFunctor.map (𝟙 properSignMarkedRecord) =
      𝟙 (properSignContextFunctor.obj properSignMarkedRecord) :=
  properSignContextFunctor.map_id properSignMarkedRecord

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
