import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathChartExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartExecution

/-! # The original nonlinear affine example runs through the chart-only decoder -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open CategoryTheory SemanticChanges

/-- Decoding the actual nonlinear chart core from its stored residuals
recovers the whole original integral Execution on that same affine test. -/
noncomputable def originalPaths_decode (r : diagram.affineCover.I₀) :
    diagram.originalExecution originalRelations ⋙ nativePolynomialPullback (diagram.affineCover.f r) ≅
      (diagram.affineChartCore originalRelations r).executionOn
        (diagram.affineChartCarriers r) (diagram.affineFrame r) :=
  originalPaths_roundtrip r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
