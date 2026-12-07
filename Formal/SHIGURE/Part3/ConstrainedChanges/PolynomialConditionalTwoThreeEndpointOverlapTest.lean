import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointNegative
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointParameterCondition

/-! # Specialization of an endpoint condition to the original D(6) test -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Endpoint compatibility includes exactly this original D(6) parameter square. -/
theorem endpointCondition_onOverlap
    (marks : ∀ r : Fin 2, SheafPolynomialEndpointIso (Interpretation.identity theory) (localData.obj r)
      (globalModel.pullback (localCover.f r)))
    (compatible : PolynomialFixedEndpointCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData globalModel (Interpretation.identity theory) marks) :
    ParameterOverlapSquare
      (readParameterOverlapLeft ((marks 0).onSort SortName.parameter))
      (readParameterOverlapRight ((marks 1).onSort SortName.parameter)) :=
  @endpointCondition_parameter marks compatible overlapScheme overlapMap (0 : Fin 2) (1 : Fin 2)
    overlapToTwo overlapToThree overlapToTwo_triangle overlapToThree_triangle

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
