import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeNativeMarkedCoefficientNegativeVertexObject

/-! # The original component is the identity transport -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative

open CategoryTheory AlgebraicGeometry
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateIndexedExecution

/-- The selected component of the original identity comparison is the object transport. -/
theorem sameWhole_atVertex :
    sameWhole.whole.hom.app selectedVertex =
      eqToHom (Functor.congr_obj sameOriginalExecution selectedVertex) :=
  Comparison.ofDiagramEq_hom_app index.theory originalRows sameOriginalExecution selectedVertex

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample.LocalizedFixedPinNegative
