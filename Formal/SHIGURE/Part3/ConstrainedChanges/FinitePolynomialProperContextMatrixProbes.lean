import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextRetainedProbeEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalProperContextMark

/-! # Authored parameter matrix entries of the original rich modulo-four record -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
  PolynomialIndexedCoefficients ActualModelExamples FinitePolynomialCandidateBaseChange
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

/-- The actual original rich edge chooses its original source and target. -/
def properMatrixEdge : finiteSpec.shape.Edge := ⟨false, true, OneEdge.step⟩

/-- Use the original whole diagram as the record and fixed source realization. -/
def properMatrixRecord : IndexedSemanticDiagram (P) (R := ZMod 4) :=
  ⟨Discrete.mk PUnit.unit, diagramModFour⟩

local notation "Pc" => indexedDiagramContextSpecs (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "Tc" => indexedContextOriginalDiagramIndex (P) (Q) (same) (T) (U)
  (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
local notation "ctx" => indexedContextObject (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "F" => FinitePolynomialConditional.endpoint (R := ZMod 4) (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
local notation "Fc" => FinitePolynomialConditional.endpoint (R := ZMod 4) (Pc) (Q) (same) (Tc) properMatrixEdge EndpointChoice.source

/-- The original groupoid keeps all authored rich native comparisons. -/
local instance properOriginalGroupoid :
    Groupoid (IndexedSemanticDiagram (P) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (P) (Q) (same) (T)

/-- The actual retained groupoid uses the same whole original context input. -/
local instance properRetainedGroupoid :
    Groupoid (IndexedSemanticDiagram (Pc) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (Pc) (Q) (same) (Tc)

/-- Every original index hom is a subsingleton in this fixture, so the
reflexive witnesses give quotient support for all pairs. A rejected
instance requires an index with distinct arrows into the fixed target. -/
theorem properMatrixSupport :
    IndexedEndpointQuotientSupport (I := I) (P) (Q) (same) (T) (U) (A)
      (Sigma.fst properMatrixRecord) (show (Q).Vertex from false) :=
  indexedEndpointQuotientSupport_of_injective (P) (Q) (same) (T) (U) (A)
    (Sigma.fst properMatrixRecord) false (fun _ _ _ _ => Subsingleton.elim _ _)

/-- The actual original whole record with either external identification,
whose original theory representative is the identity. -/
def properMatrixMarkedRecord (useSign : Bool) :
    MarkedIndexedEndpoint (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source properMatrixRecord :=
  ⟨endpointFiberObj (F) ((F).obj properMatrixRecord) properMatrixRecord
    (endpointIsoOfShape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source properMatrixRecord properMatrixRecord
      (properModFourIdentification useSign)),
    ⟨𝟙 (Sigma.fst properMatrixRecord), by
      rw [fixedEndpointAlphaAtShape_of_shape, properModFourIdentification_base]
      exact (((T).theory.toTheoryIndex.theory false).map_id (Sigma.fst properMatrixRecord)).symm⟩⟩

/-- Restrict the original record and its complete fixed identification. -/
abbrev properMatrixRestriction :=
  supportedEndpointContextFunctor (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source (U) (trees) (closed)
    (srt) (tot) (qty) (ext) (unt) (A) properMatrixRecord properMatrixSupport

/-- Original parameter coordinate at the selected source. -/
def properOriginalParameter :
    Σ s, Fin (rankAtShape finiteSpec (Q) rfl false s) :=
  ⟨SortName.parameter, (0 : Fin 1)⟩

/-- The same parameter coordinate in the actual proper restriction. -/
def properRetainedParameter (i : I) :
    Σ s, Fin (rankAtShape ((Pc) i) (Q) rfl false s) :=
  ⟨⟨SortName.parameter, NaturalInterpretationContextExamples.sort_mem_properContext
    SortName.parameter⟩, (0 : Fin 1)⟩

/-- Both authored slots at the original source use its prescribed
parameter basis and output coordinate. The variables record forward
and inverse entries of the same external identification. -/
def properOriginalProbes :
    IndexedEndpointPolynomialProbes (S := ZMod 4) (P) (Q) (same) false
      (Sigma.fst properMatrixRecord) 2 :=
  fixedEndpointTwoEntryProbes finiteSpec false (Sigma.fst properMatrixRecord) properOriginalParameter

/-- Restrict the two authored entries to the retained parameter sort. -/
def properRetainedProbes :
    IndexedEndpointPolynomialProbes (S := ZMod 4) (Pc) (Q) (same) false
      (Sigma.fst properMatrixRecord) 2 :=
  fixedEndpointTwoEntryProbes ((Pc) (Sigma.fst properMatrixRecord)) false
    (Sigma.fst properMatrixRecord) (properRetainedParameter (Sigma.fst properMatrixRecord))

/-- The actual proper restriction keeps the two parameter coordinates
and lifts their polynomial variables through the actual relative chart. -/
def properMatrixSlots :
    IndexedEndpointPolynomialProbeSupport (P) (Q) (same) properMatrixEdge EndpointChoice.source
      (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) properMatrixRecord
      properOriginalProbes properRetainedProbes where
  forwardSlot _ _ := PUnit.unit
  reverseSlot _ _ := PUnit.unit
  forward_retained _ _ := rfl
  reverse_retained _ _ := rfl
  polynomial_lift i l := by
    by_cases h : l = 0
    · simp only [properOriginalProbes, properRetainedProbes, fixedEndpointTwoEntryProbes, if_pos h, MvPolynomial.map_X,
        MvPolynomial.rename_X, Sum.map_inl]
    · simp only [properOriginalProbes, properRetainedProbes, fixedEndpointTwoEntryProbes, if_neg h, MvPolynomial.map_X,
        MvPolynomial.rename_X, Sum.map_inr]

/-- Keep the very same retained coordinate slots but replace their
polynomials by the constant one. -/
def properRetainedConstantOneProbes :
    IndexedEndpointPolynomialProbes (S := ZMod 4) (Pc) (Q) (same) false
      (Sigma.fst properMatrixRecord) 2 :=
  { properRetainedProbes with polynomial := fun _ _ => 1 }

/-- The original forward variable cannot be a lift of the constant one
for any proposed slot correspondence of this actual proper context. -/
theorem properMatrix_rejects_constant_one_probe_support :
    ¬ Nonempty (IndexedEndpointPolynomialProbeSupport (P) (Q) (same)
      properMatrixEdge EndpointChoice.source (U) (trees) (closed)
      (srt) (tot) (qty) (ext) (unt) properMatrixRecord
      properOriginalProbes properRetainedConstantOneProbes) := by
  rintro ⟨slots⟩
  let coeff := (semanticPointEquiv (R := ZMod 4) (S := ZMod 4) finiteSpec).symm diagramModFour
  have lift := slots.polynomial_lift (Sigma.fst properMatrixRecord) (0 : Fin 2)
  have evaluated := congrArg (MvPolynomial.eval₂Hom coeff.toRingHom (fun _ => (0 : ZMod 4))) lift
  have impossible : (0 : ZMod 4) = 1 := by
    simpa only [properOriginalProbes, fixedEndpointTwoEntryProbes, if_pos rfl, if_true,
      properRetainedConstantOneProbes, map_one, MvPolynomial.eval₂Hom_X'] using evaluated
  exact (by decide : (0 : ZMod 4) ≠ 1) impossible

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
