import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextMatrixEvaluation

/-! # Evaluation witnesses for the original identity and sign modulo four -/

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

/-- The whole common-shape readout returns the previously authored
external identification of this very original record. -/
private theorem properMatrixMarkedAlpha (useSign : Bool) :
    fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
      properMatrixRecord (properMatrixMarkedRecord useSign).1 =
      properModFourIdentification useSign :=
  fixedEndpointAlphaAtShape_of_shape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    properMatrixRecord properMatrixRecord (properModFourIdentification useSign)

/-- Read the original rank-one parameter basis as the original named point. -/
private theorem properMatrixBasis_point :
    originalPointEquiv finiteSpec (Q) rfl (ZMod 4) diagramModFour false
      (endpointProbeBasis (ZMod 4) properOriginalParameter) = properModFourOriginalMark := by
  have vector : (Pi.single (0 : Fin 1) (1 : ZMod 4) : Fin 1 → ZMod 4) = fun _ => 1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Pi.single_eq_same _ _
  dsimp only [endpointProbeBasis, properOriginalParameter]
  rw [vector]
  rfl

/-- The intrinsic rank coordinate is the existing original parameter readout. -/
private theorem properMatrixCoordinate_point
    (p : PolynomialIndexedPoints.Points (ZMod 4) (diagramTotalModel diagramModFour false))
    (l : Fin 1) :
    endpointProbeCoordinate (ZMod 4) properOriginalParameter
      ((originalPointEquiv finiteSpec (Q) rfl (ZMod 4) diagramModFour false).symm p) =
        properModFourParameterMark p l := by
  rcases p with ⟨s, x⟩
  have hi : l = 0 := Subsingleton.elim _ _
  subst l
  change (endpointProbeCoordinate (ZMod 4) properOriginalParameter ⟨s, x⟩) =
    properModFourParameterMark ⟨s, x⟩ 0
  cases s <;> simp [endpointProbeCoordinate, properOriginalParameter, properModFourParameterMark]

/-- The forward entry of the authored evaluation is the previously
observed original mark, on the same identity or sign record. -/
theorem properMatrixForward_value (useSign : Bool) :
    (fun _ : Fin 1 => ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord useSign)).as
        (0 : Fin 2)) =
      properModFourMarkValue (properModFourIdentification useSign)
        (properModFourIdentification_base useSign) := by
  change (fun _ : Fin 1 => fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source
    properMatrixRecord (K := ZMod 4) properOriginalProbes (properMatrixMarkedRecord useSign).1
      (0 : Fin 2)) = _
  rw [fixedEndpointProbeValue_formula, properMatrixMarkedAlpha, properModFourMarkValue_original]
  funext l
  simp only [IndexedEndpointPolynomialProbes.value, properOriginalProbes, fixedEndpointTwoEntryProbes,
    ite_true, MvPolynomial.eval₂_X, endpointProbeValues, IndexedEndpointPolynomialProbes.forwardProbe,
    externalEndpointPointEquiv_apply, externalEndpointPointReadout, Function.comp_apply]
  change endpointProbeCoordinate (ZMod 4) properOriginalParameter
    ((originalPointEquiv finiteSpec (Q) rfl (ZMod 4) diagramModFour false).symm
      (PolynomialIndexedPoints.map (ZMod 4) (properModFourIdentification useSign).hom
        (originalPointEquiv finiteSpec (Q) rfl (ZMod 4) diagramModFour false
          (endpointProbeBasis (ZMod 4) properOriginalParameter)))) = _
  rw [properMatrixBasis_point]
  exact properMatrixCoordinate_point _ l

/-- Proper restriction carries both authored coordinate values on the
same original record with either external identification. -/
theorem properMatrixRestriction_value (useSign : Bool) :
    ((properMatrixTargetEvaluation).obj ((properMatrixRestriction).obj
      (properMatrixMarkedRecord useSign))).as =
        ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord useSign)).as :=
  supportedEndpointContext_probeValue (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
    (U) (trees) (closed) (srt) (tot) (qty) (ext) (unt) (A) properMatrixRecord properMatrixSupport (K := ZMod 4)
    properOriginalProbes properRetainedProbes properMatrixSlots (properMatrixMarkedRecord useSign)

/-- The accepted original identity yields an actual (8.1) witness, whose
two coordinate entries are carried by the actual proper restriction. -/
theorem properModFour_identity_has_matrix_evaluated_image :
    ∃ x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition,
      x.fst = properMatrixMarkedRecord false ∧
        ((properMatrixConditionalMap).obj x).fst =
          (properMatrixRestriction).obj (properMatrixMarkedRecord false) ∧
        ((properMatrixConditionalMap).obj x).snd = x.snd := by
  have accepted : ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord false)).as ∈
      properMatrixCondition := by
    change (fun _ : Fin 1 => ((properMatrixSourceEvaluation).obj
      (properMatrixMarkedRecord false)).as (0 : Fin 2)) ∈
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
    rw [properMatrixForward_value]
    exact properModFourIdentification_mark.1
  let x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition :=
    ⟨properMatrixMarkedRecord false, Discrete.mk ⟨_, accepted⟩, Iso.refl _⟩
  exact ⟨x, rfl, rfl, rfl⟩

/-- Both actual forward and inverse entries are retained by the strict display of the accepted record. -/
theorem properModFour_identity_strict_matrix_witness :
    ∃ x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition,
      x.fst = properMatrixMarkedRecord false ∧ (properMatrixStrictMap.obj x).snd = x.snd := by
  obtain ⟨x, hx, _, _⟩ := properModFour_identity_has_matrix_evaluated_image
  exact ⟨x, hx, rfl⟩

/-- The rejected original sign has no actual (8.1) witness over the
same two-coordinate condition before or after the proper restriction. -/
theorem properModFour_sign_has_no_matrix_evaluated_lift :
    (¬ ∃ x : EvaluatedFiber properMatrixSourceEvaluation properMatrixCondition,
      x.fst = properMatrixMarkedRecord true) ∧
    ¬ ∃ y : EvaluatedFiber properMatrixTargetEvaluation properMatrixCondition,
      y.fst = (properMatrixRestriction).obj (properMatrixMarkedRecord true) := by
  have rejected : ((properMatrixSourceEvaluation).obj (properMatrixMarkedRecord true)).as ∉
      properMatrixCondition := by
    change (fun _ : Fin 1 => ((properMatrixSourceEvaluation).obj
      (properMatrixMarkedRecord true)).as (0 : Fin 2)) ∉
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
    rw [properMatrixForward_value]
    exact properModFourIdentification_mark.2
  constructor
  · rintro ⟨x, hx⟩
    exact rejected (by
      rw [← hx, Discrete.eq_of_hom x.iso.hom]
      exact x.snd.as.property)
  · rintro ⟨y, hy⟩
    exact rejected (by
      rw [← properMatrixRestriction_value true, ← hy, Discrete.eq_of_hom y.iso.hom]
      exact y.snd.as.property)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
