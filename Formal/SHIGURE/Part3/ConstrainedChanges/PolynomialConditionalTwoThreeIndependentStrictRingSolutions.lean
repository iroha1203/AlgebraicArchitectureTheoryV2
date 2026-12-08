import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentRingSolutions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalStrictConditionalExistence

/-! # The same authored affine point criterion in the actual strict presentation -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory
open PolynomialCandidateIndexedExecution PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- The ring point over the transported original pin exists exactly when
the strict conditional presentation has an object that collapses to the
given complete original native endpoint record. -/
theorem chartRingPointOverOriginal_iff_strictConditional (i : Fin 2) :
    let unitValues : Set (Γ(localCover.X i, ⊤) : Type) := {v | IsUnit v}
    let endpoint := strictEndpointPresentation (chartGatedEdgeMap i) .source (chartFixedTarget i)
    let displayed := evaluatedPresentation endpoint (chartGatedObservation i) unitValues
    chartRingPointOverOriginal i ↔
      ∃ x : EvaluatedFiber (endpoint.functor ⋙ chartGatedObservation i) unitValues,
        (displayed.functor.obj x).fst = chartGatedEndpoint i :=
  (chartRingPointOverOriginal_iff_conditional i).trans
    (strictEvaluatedPresentation_exists_over (chartGatedEdgeMap i) .source (chartFixedTarget i)
      (chartGatedObservation i) {v | IsUnit v} (chartGatedEndpoint i)).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
