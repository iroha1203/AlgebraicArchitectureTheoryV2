import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearPreservation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.UniversalLinearMatrixBasicExamples

/-! # Independent Lawful endpoints do not make every fixed linear map preserve primitives

The x²+p model retains its original Law at both endpoints. Identity preserves
its actual primitives at every algebra. Doubling only state fixes parameter
and observation-value carriers, but fails the original nonlinear quantity.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.StructureLinearBasicExamples

open ActualModelExamples LinearPrimitiveBasicExamples UniversalLinearMatrixBasicExamples

/-- The raw condition includes the original identity of the actual nonlinear model. -/
theorem identity_preserves : StructureLinearPreservesAll (Interpretation.identity theory)
    natural natural identityChange.val :=
  (structureLinearPreservesAll_models_iff (Interpretation.identity theory)
    model model identityChange.val).2 identityChange.property

/-- Fixing the shared data does not remove the nonlinear preservation equations. -/
theorem stateDoubling_not_preserves :
    ¬ StructureLinearPreservesAll (Interpretation.identity theory)
      natural natural stateDoublingFamily := by
  intro h
  exact UniversalLinearMatrixBasicExamples.stateDoubling_not_preserves
    ((structureLinearPreservesAll_models_iff (Interpretation.identity theory)
      model model stateDoublingFamily).1 h)

/-- The raw total expression agrees with the existing actual-model residual. -/
theorem total_residual_model (f : signature.Total) (j : Fin 1) :
    totalStructureLinearResidual (Interpretation.identity theory) natural natural
      stateDoublingFamily.matrices f j =
      totalLinearResidual (Interpretation.identity theory) model model
        stateDoublingFamily.matrices f j := rfl

/-- The raw quantity expression is likewise the original actual-model residual. -/
theorem quantity_residual_model (q : signature.Quantity) (j : Fin 1) :
    quantityStructureLinearResidual (Interpretation.identity theory) natural natural
      stateDoublingFamily.matrices q j =
      quantityLinearResidual (Interpretation.identity theory) model model
        stateDoublingFamily.matrices q j := rfl

end SHIGURE.PolynomialRealizations.StructureLinearBasicExamples
