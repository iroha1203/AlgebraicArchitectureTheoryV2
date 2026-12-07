import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeParameterOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeWrongEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRejectSquareAlong

/-! # The original wrong endpoint fails the D(6) parameter square -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
open AlgebraicGeometry CategoryTheory SemanticChanges
open ActualModelExamples SheafPolynomialQuadraticExamples

/-- The left D(6) leg reads the actual source mark on D(2). -/
abbrev readParameterOverlapLeft
    (e : (localData.obj (0 : Fin 2)).str.carrier SortName.parameter ≅
      (Scheme.Modules.pullback (localMap 0)).obj line) :=
  (Scheme.Modules.pullback overlapToTwo).map e.hom

/-- The right D(6) leg reads the actual source mark on D(3). -/
abbrev readParameterOverlapRight
    (e : (localData.obj (1 : Fin 2)).str.carrier SortName.parameter ≅
      (Scheme.Modules.pullback (localMap 1)).obj line) :=
  (Scheme.Modules.pullback overlapToThree).map e.hom

/-- The two actual carrier components of the same whole negative endpoint
fail to commute with the original transitions on D(6). -/
theorem wrongFixedEndpoint_not_overlap :
    ¬ ParameterOverlapSquare
      (readParameterOverlapLeft ((wrongFixedEndpoint 0).onSort SortName.parameter))
      (readParameterOverlapRight ((wrongFixedEndpoint 1).onSort SortName.parameter)) :=
  rejectSquareAlong ParameterOverlapSquare
    (congrArg readParameterOverlapLeft (wrongFixedEndpoint_parameter 0))
    (congrArg readParameterOverlapRight (wrongFixedEndpoint_parameter 1))
    badParameterMark_not_overlap

end SHIGURE.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
