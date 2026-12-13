import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModeDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonExamples

/-! # State squares for the bounded polynomial mode

The nonlinear model supplies a collapse square and a failed comparison with the identity.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace FramedModeExamples

open SheafPolynomialQuadraticExamples SheafPolynomialComparisonExamples

/-- The existing independent nonlinear model and noninvertible collapse
supply a positive state square in the actual whole polynomial mode. -/
theorem collapse_modeSquare :
    (boundedModeComparisonData (Iso.refl ActualModelExamples.theory)
      (Iso.refl ActualModelExamples.theory) rfl rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint)).StateSquare
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel collapseChange)
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel collapseChange) (ObjectProperty.hom_ext _ rfl) :=
  (boundedModeComparison_stateSquare_iff _ _ rfl rfl collapseChange collapseChange rfl _).2
    collapse_rawComparisonSquare

/-- The same original endpoints reject collapse versus identity in the
actual whole mode; the original unit point witnesses the failed square. -/
theorem collapse_identity_not_modeSquare :
    ¬ (boundedModeComparisonData (Iso.refl ActualModelExamples.theory)
      (Iso.refl ActualModelExamples.theory) rfl rfl
      (quadraticIdentityEndpoint, quadraticIdentityEndpoint)).StateSquare
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel collapseChange)
        (boundedModeChange (Interpretation.identity ActualModelExamples.theory)
          quadraticModel quadraticModel quadraticIdentityChange) (ObjectProperty.hom_ext _ rfl) := by
  intro square
  exact collapse_identity_not_rawComparisonSquare
    ((boundedModeComparison_stateSquare_iff _ _ rfl rfl collapseChange quadraticIdentityChange rfl _).1 square)

end FramedModeExamples
end SHIGURE.PolynomialRealizations
