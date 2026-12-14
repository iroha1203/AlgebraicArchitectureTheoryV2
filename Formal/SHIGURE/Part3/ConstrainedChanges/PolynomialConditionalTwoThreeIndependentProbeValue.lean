import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentPinnedRecord
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentTransportedProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbeReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndependentFixedProbeValue

/-! # The signed value of the admitted independent original collapse -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
open PolynomialCandidateIndexedExecution PolynomialCandidatePointPairwise
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Read lawful state-marked diagrams on each localization to evaluate the admitted collapse in
Construction 8.8. -/
private abbrev chartRead (i : Fin 2) :=
  readIndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i)

/-- Map the integer coefficients of the common probe polynomial into each chart's sections for
Equation (8.1). -/
private abbrev chartSectionCoeff (i : Fin 2) : ℤ →+* Γ(localCover.X i, ⊤) :=
  Int.castRingHom _

/-- The discrete singleton index fixes the state label, making the chosen name compatible with
comparisons in Construction 8.8. -/
private theorem chartStateLabel_map {t u : ChartIndex} (f : t ⟶ u) :
    (originalFixedProbeLabels chartIndex (markedIndexedEndpointVertex collapseEdge .source)).labels.map f
      (stateLabel t) = stateLabel u := by
  have indexEq : t = u := Subsingleton.elim _ _
  subst u
  let labels := (originalFixedProbeLabels chartIndex (markedIndexedEndpointVertex collapseEdge .source)).labels
  have identity : f = 𝟙 t := Subsingleton.elim _ _
  have mapped : labels.map f = 𝟙 (labels.obj t) :=
    (congrArg (fun h : t ⟶ t => labels.map h) identity).trans (labels.map_id t)
  exact congrArg (fun h : labels.obj t ⟶ labels.obj t => h (stateLabel t)) mapped

/-- Evaluate the given mark of the actual independent record after the
same whole fixed-target identification in the gated category. -/
def chartGatedObservation (i : Fin 2) :
    RecordEndpointFiber (chartGatedEdgeMap i) .source (chartFixedTarget i) ⥤ Discrete (Γ(localCover.X i, ⊤) : Type) :=
  gatedIndependentIndexedProbe chartIndex (chartBase i) (chartGate i) collapseEdge .source (chartFixedTarget i)
    1 stateLabel (fun _ => rfl) (chartProbeForward i) (chartProbeReverse i) (chartSectionCoeff i)
    twoThreeEndpointProbePolynomial chartStateLabel_map

/-- Apply the signed endpoint map to the named state frame to compute the actual transported input
of the Construction 8.8 probe. -/
private theorem chartTransportedPin_read (i : Fin 2) :
    (PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf (localCover.X i) 1)).map
      (chartNativeAlpha i).hom
      ((independentNamedPins chartIndex (chartRead i)).pin (chartAdmittedRecord i).obj 1
        (markedIndexedEndpointVertex collapseEdge .source)
        (independentFixedProbeName chartIndex (chartRead i) (markedIndexedEndpointVertex collapseEdge .source)
          (stateLabel (Discrete.mk ())) rfl)) =
      (chartTransportedPin i).val :=
  (congrArg ((PolynomialCandidateNativePins.functor (Marked.freeModuleSheaf (localCover.X i) 1)).map
    (chartNativeAlpha i).hom) (chartNamedFixedPin i)).trans (chartNativeAlpha_pin i)

/-- Read the selected collapse generator on all lawful marked records to define the evaluation
before admission in Construction 8.8. -/
private abbrev chartUnderlyingEdge (i : Fin 2) :=
  markedIndexedEdgeReadout (ofIndependentDiagrams
    (alignment := fun _ : ChartIndex => (rfl : stateSpec.shape = stateSpec.shape)) (chartRead i))
    chartIndex.theory (independentNamedPins chartIndex (chartRead i)) collapseEdge

/-- Forget the proof of collapse admission while retaining the source identification to evaluate the
underlying record in Construction 8.8. -/
private def chartUnderlyingEndpoint (i : Fin 2) :
    RecordEndpointFiber (chartUnderlyingEdge i) .source (chartFixedTarget i) :=
  ⟨(chartGatedEndpoint i).fst.obj, (chartGatedEndpoint i).snd, (chartGatedEndpoint i).iso⟩

/-- Use the transported rank-one pin to reduce the independent evaluation in Equation (8.1) to the
original signed member value. -/
private theorem chartIndependentObservation_value (i : Fin 2) :
    ((independentIndexedFixedProbeEvaluation chartIndex (chartRead i) collapseEdge .source (chartFixedTarget i)
        1 stateLabel (fun _ => rfl) (chartProbeForward i) (chartProbeReverse i) (chartSectionCoeff i)
        twoThreeEndpointProbePolynomial chartStateLabel_map).obj
        (chartUnderlyingEndpoint i)).as =
      twoThreeOriginalMemberProbeValue i :=
  (independentIndexedFixedProbeEvaluation_source_value
    chartIndex (chartRead i) collapseEdge (chartFixedTarget i) 1 stateLabel (fun _ => rfl)
    (chartProbeForward i) (chartProbeReverse i) (chartSectionCoeff i) twoThreeEndpointProbePolynomial
    chartStateLabel_map (chartUnderlyingEndpoint i) (chartTransportedPin i)
    (chartTransportedPin_read i)).trans (chartTransportedPin_value i)

/-- The gated evaluator reads the original signed value at the actual
independent record and its given whole α. -/
theorem chartGatedObservation_value (i : Fin 2) :
    ((chartGatedObservation i).obj (chartGatedEndpoint i)).as = twoThreeOriginalMemberProbeValue i :=
  (gatedIndependentIndexedProbe_readout chartIndex (chartBase i) (chartGate i)
    collapseEdge .source (chartFixedTarget i) 1 stateLabel (fun _ => rfl)
    (chartProbeForward i) (chartProbeReverse i) (chartSectionCoeff i) twoThreeEndpointProbePolynomial
    chartStateLabel_map (chartGatedEndpoint i)).trans (chartIndependentObservation_value i)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
