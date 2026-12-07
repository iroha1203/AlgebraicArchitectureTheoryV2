import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMarkInput
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

/-! # The parameter compatibility inherited from the original endpoint condition -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The original fixed model uses its original line for this interpreted parameter. -/
theorem endpointParameterTarget_carrier :
    globalModel.str.carrier ((Interpretation.identity theory).onSort SortName.parameter) = line := rfl

/-- The selected parameter marks have the original compatibility on all tests. -/
theorem endpointCondition_parameter
    (marks : ∀ r : Fin 2, SheafPolynomialEndpointIso (Interpretation.identity theory) (localData.obj r)
      (globalModel.pullback (localCover.f r)))
    (compatible : PolynomialFixedEndpointCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData globalModel (Interpretation.identity theory) marks) :
    PolynomialFixedMarkCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData SortName.parameter line line_finiteLocallyFree.quasiCoherent
      (fun r => (marks r).onSort SortName.parameter) :=
  @compatible SortName.parameter

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
