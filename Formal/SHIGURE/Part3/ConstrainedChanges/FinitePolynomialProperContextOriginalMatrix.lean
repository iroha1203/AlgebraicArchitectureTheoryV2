import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointShapeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointConstantFixedCoordinate
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalProperContextMark

/-! # Actual original matrix evaluation on the modulo-four endpoint -/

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
/-- The actual original rich edge chooses its original source and target. -/
def properMatrixEdge : finiteSpec.shape.Edge := ⟨false, true, OneEdge.step⟩

/-- Use the original whole diagram as the record and fixed source realization. -/
def properMatrixRecord : IndexedSemanticDiagram (P) (R := ZMod 4) :=
  ⟨Discrete.mk PUnit.unit, diagramModFour⟩

local notation "F" => FinitePolynomialConditional.endpoint (R := ZMod 4) (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
/-- The original groupoid keeps all authored rich native comparisons. -/
local instance FinitePolynomialProperContextOriginalMatrixGroupoid :
    Groupoid (IndexedSemanticDiagram (P) (R := ZMod 4)) :=
  indexedSemanticGroupoid (R := ZMod 4) (P) (Q) (same) (T)

/-- Original parameter coordinate at the selected source. -/
def properOriginalParameter :
    Σ s, Fin (rankAtShape finiteSpec (Q) rfl false s) :=
  ⟨SortName.parameter, (0 : Fin 1)⟩

/-- Both authored slots at the original source use its prescribed
parameter basis and output coordinate. The variables record forward
and inverse entries of the same external identification. -/
def properOriginalProbes :
    IndexedEndpointPolynomialProbes (S := ZMod 4) (P) (Q) (same) false
      (Sigma.fst properMatrixRecord) 2 :=
  fixedEndpointTwoEntryProbes finiteSpec false (Sigma.fst properMatrixRecord) properOriginalParameter

/-- Use the actual identity or sign as the external identification of the
same original rich endpoint record. -/
def properMatrixOriginalRecord (useSign : Bool) :
    EndpointFiber (F) ((F).obj properMatrixRecord) :=
  endpointFiberObj (F) ((F).obj properMatrixRecord) properMatrixRecord
    (endpointIsoOfShape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source properMatrixRecord
      properMatrixRecord (properModFourIdentification useSign))

/-- The sole index endomorphism is its actual identity. -/
private theorem properMatrixIndexIdentity (i : I) (f : i ⟶ i) : f = 𝟙 i :=
  Subsingleton.elim _ _

/-- The original fixed block supplies this parameter name and all its vectors. -/
private def properOriginalFixedName : FixedNames finiteSpec (Q) rfl false :=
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

/-- Test the same original equality and unit on the forward entry.
The subset still records the whole two-entry evaluation. -/
def properMatrixCondition : Set (Fin 2 → ZMod 4) :=
  (fun values _ => values (0 : Fin 2)) ⁻¹'
    PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)

/-- Evaluate both matrix entries on all comparisons of the original record. -/
abbrev properMatrixOriginalEvaluation :=
  fixedEndpointProbeEvaluation (T) properMatrixEdge EndpointChoice.source
    properMatrixRecord (K := ZMod 4) properOriginalProbes properOriginalProbesInvariant

/-- The whole common-shape readout returns the previously authored
external identification of this very original record. -/
private theorem properMatrixOriginalAlpha (useSign : Bool) :
    fixedEndpointAlphaAtShape (P) (Q) (same) (T) properMatrixEdge EndpointChoice.source
      properMatrixRecord (properMatrixOriginalRecord useSign) =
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
theorem properMatrixOriginalForward_value (useSign : Bool) :
    (fun _ : Fin 1 => ((properMatrixOriginalEvaluation).obj (properMatrixOriginalRecord useSign)).as
        (0 : Fin 2)) =
      properModFourMarkValue (properModFourIdentification useSign)
        (properModFourIdentification_base useSign) := by
  change (fun _ : Fin 1 => fixedEndpointProbeValue (T) properMatrixEdge EndpointChoice.source
    properMatrixRecord (K := ZMod 4) properOriginalProbes (properMatrixOriginalRecord useSign)
      (0 : Fin 2)) = _
  rw [fixedEndpointProbeValue_formula, properMatrixOriginalAlpha, properModFourMarkValue_original]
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

/-- The two actual external identifications have different admissibility
on the original independently evaluated matrix. -/
theorem properMatrixOriginal_identity_and_sign :
    ((properMatrixOriginalEvaluation).obj (properMatrixOriginalRecord false)).as ∈ properMatrixCondition ∧
    ((properMatrixOriginalEvaluation).obj (properMatrixOriginalRecord true)).as ∉ properMatrixCondition := by
  have known := properModFourMark_identity_and_sign
  constructor
  · change (fun _ : Fin 1 => ((properMatrixOriginalEvaluation).obj
      (properMatrixOriginalRecord false)).as 0) ∈
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
    rw [properMatrixOriginalForward_value]
    exact known.1
  · change (fun _ : Fin 1 => ((properMatrixOriginalEvaluation).obj
      (properMatrixOriginalRecord true)).as 0) ∉
        PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit (ZMod 4)
    rw [properMatrixOriginalForward_value]
    exact known.2

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
