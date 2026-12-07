import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedPullbackTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointContextFunctor
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointFixedPinEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalProperContextMark

/-! # The original proper modulo-four example in the evaluated pullback

The rich whole record and its selected source remain independent of the
external identification. The same retained mark accepts the identity
and excludes the sign from the actual value-constrained groupoid.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory CategoryTheory.Limits DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample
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
private def originalEdge : finiteSpec.shape.Edge := ⟨false, true, OneEdge.step⟩

/-- Use the original whole diagram as the record and fixed source realization. -/
private def originalRecord : IndexedSemanticDiagram (P) (R := ZMod 4) :=
  ⟨Discrete.mk PUnit.unit, diagramModFour⟩

local notation "Pc" => indexedDiagramContextSpecs (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "Tc" => indexedContextOriginalDiagramIndex (P) (Q) (same) (T) (U)
  (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A)
local notation "ctx" => indexedContextObject (P) (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt)
local notation "F" => FinitePolynomialConditional.endpoint (R := ZMod 4) (P) (Q) (same) (T) originalEdge EndpointChoice.source
local notation "Fc" => FinitePolynomialConditional.endpoint (R := ZMod 4) (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source

/-- The original groupoid keeps all authored rich native comparisons. -/
local instance properOriginalGroupoid :
    Groupoid (IndexedSemanticDiagram (P) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (P) (Q) (same) (T)

/-- The actual retained groupoid uses the same whole original context input. -/
local instance properRetainedGroupoid :
    Groupoid (IndexedSemanticDiagram (Pc) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (Pc) (Q) (same) (Tc)

/-- The singleton original index has at most one arrow between any pair
of indices. Its already supported reflexive witnesses suffice. -/
private theorem properEndpointSupport :
    IndexedEndpointQuotientSupport (I := I) (P) (Q) (same) (T) (U) (A)
      (Sigma.fst originalRecord) (show (Q).Vertex from false) :=
  indexedEndpointQuotientSupport_of_injective (P) (Q) (same) (T) (U) (A)
    (Sigma.fst originalRecord) false (fun _ _ _ _ => Subsingleton.elim _ _)

/-- The actual original whole record with either external identification,
whose original theory representative is the identity. -/
private def markedRecord (useSign : Bool) :
    MarkedIndexedEndpoint (P) (Q) (same) (T) originalEdge EndpointChoice.source originalRecord :=
  ⟨endpointFiberObj (F) ((F).obj originalRecord) originalRecord
    (endpointIsoOfShape (P) (Q) (same) (T) originalEdge EndpointChoice.source originalRecord originalRecord
      (properModFourIdentification useSign)),
    ⟨𝟙 (Sigma.fst originalRecord), by
      rw [fixedEndpointAlphaAtShape_of_shape, properModFourIdentification_base]
      exact (((T).theory.toTheoryIndex.theory false).map_id (Sigma.fst originalRecord)).symm⟩⟩

/-- Restrict the original record and its complete fixed identification. -/
private abbrev restrictRecord :=
  supportedEndpointContextFunctor (P) (Q) (same) (T) originalEdge EndpointChoice.source (U) (trees) (closed)
    (srt) (tot) (qty) (ext) (unt) (A) originalRecord properEndpointSupport

/-- The false fixed block and its false sort name identify the retained
parameter sort. Its original rank-one test vector is one. -/
private def retainedPin (i : I) :
    (((Tc).nativeData (R := ZMod 4)).fixed.labels (ZMod 4) false).obj i :=
  ⟨⟨⟨false, rfl⟩, false⟩, fun _ => 1⟩

/-- The singleton translation fixes the retained named vector. -/
private theorem retainedPin_natural {i j : I} (f : i ⟶ j) :
    (((Tc).nativeData (R := ZMod 4)).fixed.labels (ZMod 4) false).map f (retainedPin i) =
      retainedPin j := by
  have h : j = i := congrArg Discrete.mk (Subsingleton.elim j.as i.as)
  subst j
  have hf : f = 𝟙 i := Subsingleton.elim _ _
  subst f
  exact congrFun ((((Tc).nativeData (R := ZMod 4)).fixed.labels (ZMod 4) false).map_id i) (retainedPin i)

/-- The complete retained groupoid evaluates the vector read through its
whole fixed endpoint identification. -/
private def retainedEvaluation :
    EndpointFiber (Fc) ((Fc).obj ((ctx) originalRecord)) ⥤ Discrete (Fin 1 → ZMod 4) where
  obj x := Discrete.mk (properModFourContextMarkReadout
    (fixedEndpointPinValue (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source ((ctx) originalRecord)
      (ZMod 4) retainedPin x))
  map f := eqToHom (congrArg (fun p => Discrete.mk (properModFourContextMarkReadout p))
    (fixedEndpointPinValue_comparison (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source
      ((ctx) originalRecord) (ZMod 4) retainedPin retainedPin_natural f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Read the authored mark from the actual retained evaluation functor. -/
private theorem retainedEvaluation_value (x : EndpointFiber (Fc) ((Fc).obj ((ctx) originalRecord))) :
    ((retainedEvaluation).obj x).as =
      properModFourContextMarkReadout
        (fixedEndpointPinValue (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source
          ((ctx) originalRecord) (ZMod 4) retainedPin x) :=
  rfl

/-- The actual restricted endpoint evaluates the original mark at both
specified external identifications. -/
private theorem retainedEvaluation_markedRecord (useSign : Bool) :
    ((retainedEvaluation).obj ((restrictRecord).obj (markedRecord useSign))).as =
      properModFourMarkValue (properModFourIdentification useSign)
        (properModFourIdentification_base useSign) := by
  rw [retainedEvaluation_value, properModFourMarkValue_readout]
  apply congrArg properModFourContextMarkReadout
  change fixedEndpointPinValue (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source ((ctx) originalRecord)
    (ZMod 4) retainedPin ((restrictRecord).obj (markedRecord useSign)) = _
  unfold fixedEndpointPinValue
  change (PolynomialIndexedPoints.functor (ZMod 4)).map
    (fixedEndpointAlphaAtShape (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source ((ctx) originalRecord)
      (supportedEndpointContextObject (P) (Q) (same) (T) originalEdge EndpointChoice.source (U) (trees) (closed)
        (srt) (tot) (qty) (ext) (unt) (A) originalRecord (markedRecord useSign))).hom _ = _
  rw [show (fixedEndpointAlphaAtShape (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source ((ctx) originalRecord)
      (supportedEndpointContextObject (P) (Q) (same) (T) originalEdge EndpointChoice.source (U) (trees) (closed)
        (srt) (tot) (qty) (ext) (unt) (A) originalRecord (markedRecord useSign))) =
      supportedEndpointContextAlpha (P) (Q) (same) (T) originalEdge EndpointChoice.source (U) (trees) (closed)
        (srt) (tot) (qty) (ext) (unt) (A) originalRecord (markedRecord useSign) from
    fixedEndpointAlphaAtShape_of_shape (Pc) (Q) (same) (Tc) originalEdge EndpointChoice.source _ _ _]
  unfold supportedEndpointContextAlpha
  simp only [markedRecord, fixedEndpointAlphaAtShape_of_shape] <;> rfl

local notation "V" => PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
local notation "sourceEvaluation" => restrictRecord ⋙ retainedEvaluation

/-- Proper restriction acts on the actual original evaluated pullback and
carries the permitted subset witness unchanged. -/
private def properEvaluatedRecordMap :
    EvaluatedFiber (sourceEvaluation) (V) ⥤ EvaluatedFiber retainedEvaluation (V) :=
  evaluatedPullbackTransport (sourceEvaluation) retainedEvaluation (V) restrictRecord (fun _ => rfl)

/-- The identity gives a solution of (8.1). Its proper-context image
keeps the same permitted value witness. -/
theorem properModFour_identity_has_evaluated_image :
    ∃ x : EvaluatedFiber (sourceEvaluation) (V),
      x.fst = markedRecord false ∧
        ((properEvaluatedRecordMap).obj x).fst = (restrictRecord).obj (markedRecord false) ∧
        ((properEvaluatedRecordMap).obj x).snd = x.snd := by
  have accepted : ((sourceEvaluation).obj (markedRecord false)).as ∈ (V) :=
    (retainedEvaluation_markedRecord false).symm ▸ properModFourIdentification_mark.1
  let x : EvaluatedFiber (sourceEvaluation) (V) :=
    ⟨markedRecord false, Discrete.mk ⟨_, accepted⟩, Iso.refl _⟩
  exact ⟨x, rfl, rfl, rfl⟩

/-- The same subset excludes every lift of the original external sign,
both before and after the actual proper context restriction. -/
theorem properModFour_sign_has_no_evaluated_lift :
    (¬ ∃ x : EvaluatedFiber (sourceEvaluation) (V), x.fst = markedRecord true) ∧
      ¬ ∃ y : EvaluatedFiber retainedEvaluation (V),
        y.fst = (restrictRecord).obj (markedRecord true) := by
  have rejected : ((retainedEvaluation).obj ((restrictRecord).obj (markedRecord true))).as ∉ (V) :=
    (retainedEvaluation_markedRecord true).symm ▸ properModFourIdentification_mark.2
  constructor
  · rintro ⟨x, hx⟩
    apply rejected
    change ((sourceEvaluation).obj (markedRecord true)).as ∈ (V)
    rw [← hx, Discrete.eq_of_hom x.iso.hom]
    exact x.snd.as.property
  · rintro ⟨y, hy⟩
    apply rejected
    rw [← hy, Discrete.eq_of_hom y.iso.hom]
    exact y.snd.as.property

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
