import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNamedExecutionRoundtrip

/-! # The nonlinear original named path reconstructs through its actual affine readout -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory SemanticChanges

/-- Each simultaneous original affine chart recovers the whole
independent integral Execution after coefficient restriction. -/
noncomputable def originalPaths_roundtrip (r : diagram.affineCover.I₀) :
    diagram.originalExecution originalRelations ⋙ nativePolynomialPullback (diagram.affineCover.f r) ≅
      diagram.affineChartCoreExecution originalRelations r :=
  diagram.affineChartCoreExecution_recovers originalRelations r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
