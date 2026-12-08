import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentNativeAlpha
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels

/-! # The same actual marked collapse enters the gated fixed-endpoint fiber -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialSupportedTerminals PolynomialCandidateIndexedExecution
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise.RawPairwiseGL

abbrev ChartIndex := Discrete Unit
abbrev chartIndex := constantOriginalDiagramIndex stateSpec ChartIndex

abbrev chartObject (i : Fin 2) :=
  Σ t : ChartIndex, IndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i) t

local instance chartNativeGroupoid (i : Fin 2) : Groupoid (chartObject i) :=
  independentLawfulGroupoid chartIndex (chartBase i)

/-- Keep the independently supplied original source model as the local admission property. -/
def chartGate (i : Fin 2) : IndependentLawfulGate chartIndex (chartBase i) :=
  fun d => d.2.1.model .source = localModel i

/-- The original first collapse generator is selected in the two-fiber product. -/
abbrev collapseEdge : stateSpec.shape.Edge :=
  ⟨.source, .target, PolynomialCandidateNativeDescentGate.leftGenerator⟩

/-- The selected label is the original state frame at the source vertex. -/
abbrev stateLabel (t : ChartIndex) :
    (originalFixedProbeLabels chartIndex (markedIndexedEndpointVertex collapseEdge .source)).labels.obj t :=
  ⟨⟨(), rfl⟩, ()⟩

abbrev chartAdmittedRecord (i : Fin 2) : ObjectProperty.FullSubcategory (chartGate i) :=
  ⟨⟨Discrete.mk (), ⟨chartRecord i, chartRecord_law i⟩⟩, rfl⟩

abbrev chartFixedTarget (i : Fin 2) : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics (localCover.X i))) :=
  Core.mk (chartNativeTarget i)

abbrev chartGatedEdgeMap (i : Fin 2) :=
  gatedIndependentIndexedEdge chartIndex (chartBase i) (chartGate i) collapseEdge

/-- The actual record retains the original whole signed external identification. -/
def chartGatedEndpoint (i : Fin 2) :
    RecordEndpointFiber (chartGatedEdgeMap i) .source (chartFixedTarget i) :=
  endpointFiberObj (chartGatedEdgeMap i ⋙ EndpointChoice.source.functor _)
    (chartFixedTarget i) (chartAdmittedRecord i) (Core.isoMk (chartNativeAlpha i))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
