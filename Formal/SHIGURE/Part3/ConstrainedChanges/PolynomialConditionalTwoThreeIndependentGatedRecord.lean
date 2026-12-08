import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentNativeAlpha
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalGatedIndependentProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels

/-! # The same actual marked collapse enters the gated fixed-endpoint fiber

## Implementation notes

Admission uses the native isomorphism class of the prescribed source. The
source component of every original marked comparison transports admission
along that class. The fixed-target identification remains additional data
of the endpoint fiber and is the original signed comparison in this example.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialSupportedTerminals PolynomialCandidateIndexedExecution
open ActualModelExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise.RawPairwiseGL

/-- The single original diagram shape has a one-object comparison index. -/
abbrev ChartIndex := Discrete Unit
/-- Use the constant original index on the authored state-marked diagram. -/
abbrev chartIndex := constantOriginalDiagramIndex stateSpec ChartIndex

/-- The original marked records satisfying the named path relation on this chart. -/
abbrev chartObject (i : Fin 2) :=
  Σ t : ChartIndex, IndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i) t

local instance chartNativeGroupoid (i : Fin 2) : Groupoid (chartObject i) :=
  independentLawfulGroupoid chartIndex (chartBase i)

/-- The original first collapse generator is selected in the two-fiber product. -/
abbrev collapseEdge : stateSpec.shape.Edge :=
  ⟨.source, .target, PolynomialCandidateNativeDescentGate.leftGenerator⟩

private abbrev chartSource (i : Fin 2) :
    chartObject i ⥤ ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics (localCover.X i))) :=
  let read := readIndependentLawfulObjects (P := fun _ : ChartIndex => stateSpec) (chartBase i)
  markedIndexedEdgeReadout
    (ofIndependentDiagrams (alignment := fun _ : ChartIndex => (rfl : stateSpec.shape = stateSpec.shape)) read)
    chartIndex.theory (independentNamedPins chartIndex read) collapseEdge ⋙ EndpointChoice.source.functor _

/-- Admit records whose original source belongs to the prescribed native model isomorphism class. -/
def chartGate (i : Fin 2) : IndependentLawfulGate chartIndex (chartBase i) :=
  fun d => Nonempty ((chartSource i).obj d ≅ Core.mk (chartNativeSource i))

/-- Every original marked comparison preserves and reflects admission via
its source component. -/
theorem chartGate_comparison (i : Fin 2) {d e : chartObject i} (f : d ⟶ e) :
    chartGate i d ↔ chartGate i e := by
  let source := (chartSource i).mapIso (asIso f)
  exact ⟨fun ⟨a⟩ => ⟨source.symm ≪≫ a⟩, fun ⟨a⟩ => ⟨source ≪≫ a⟩⟩

/-- The selected label is the original state frame at the source vertex. -/
abbrev stateLabel (t : ChartIndex) :
    (originalFixedProbeLabels chartIndex (markedIndexedEndpointVertex collapseEdge .source)).labels.obj t :=
  ⟨⟨(), rfl⟩, ()⟩

/-- The signed example record belongs to the prescribed native source class. -/
abbrev chartAdmittedRecord (i : Fin 2) : ObjectProperty.FullSubcategory (chartGate i) :=
  ⟨⟨Discrete.mk (), ⟨chartRecord i, chartRecord_law i⟩⟩, ⟨Iso.refl (Core.mk (chartNativeSource i))⟩⟩

/-- The independently fixed target of the original signed identification on this chart. -/
abbrev chartFixedTarget (i : Fin 2) : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics (localCover.X i))) :=
  Core.mk (chartNativeTarget i)

/-- Read the selected original collapse on the admitted marked records. -/
abbrev chartGatedEdgeMap (i : Fin 2) :=
  gatedIndependentIndexedEdge chartIndex (chartBase i) (chartGate i) collapseEdge

/-- The actual record retains the original whole signed external identification. -/
def chartGatedEndpoint (i : Fin 2) :
    RecordEndpointFiber (chartGatedEdgeMap i) .source (chartFixedTarget i) :=
  endpointFiberObj (chartGatedEdgeMap i ⋙ EndpointChoice.source.functor _)
    (chartFixedTarget i) (chartAdmittedRecord i) (Core.isoMk (chartNativeAlpha i))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
