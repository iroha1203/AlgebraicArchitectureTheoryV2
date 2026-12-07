import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeEndpointOverlapTest

/-! # The wrong fixed endpoint is incompatible on the original cover -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- Whole endpoint compatibility would imply the rejected original D(6) square. -/
theorem wrongFixedEndpoint_not_compatible :
    ¬ PolynomialFixedEndpointCompatible actualEquations (fun _ => 1) quadraticBounds localCover
      localData globalModel (Interpretation.identity theory) wrongFixedEndpoint :=
  fun compatible => wrongFixedEndpoint_not_overlap (endpointCondition_onOverlap wrongFixedEndpoint (@compatible))

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
