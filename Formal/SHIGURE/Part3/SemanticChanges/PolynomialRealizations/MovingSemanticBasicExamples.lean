import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingSemanticPoints
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFixedMismatchExamples

/-! # Independent semantic inputs before quotient classification

The original nonlinear model with identity is an input point without using
any universal construction. The Lawful shifted model is excluded by its
actual nullary fixed primitive, independently of coordinates.
-/
noncomputable section
namespace SHIGURE.PolynomialRealizations.MovingSemanticBasicExamples
open ActualModelExamples MovingPrimitiveBasicExamples BoundedPrimitiveBasicExamples
  LinearPrimitiveBasicExamples MovingFixedMismatchExamples

/-- The original Lawful nonlinear models and identity form an independent semantic point. -/
def identitySemanticPoint :
    MovingSemanticPoint validEquations validEquations quadraticBounds quadraticBounds fixedData where
  source := model
  target := model
  sourceBound := natural_hasQuadraticBounds
  targetBound := natural_hasQuadraticBounds
  change := ⟨identityChange, (fixesSharedSorts_iff_fixedMatrices _ _ _).2 identity_fixed⟩
  sourceFixed := (model.fixedPolynomialReduct_iff_actual_reduct
    fixedData.sourceNames fixedData.sourceRanks fixedData.data).1 source_fixed
  targetFixed := (model.fixedPolynomialReduct_iff_actual_reduct
    fixedData.targetNames fixedData.targetRanks fixedData.data).1 source_fixed

/-- The independent input retains the original whole source and target models. -/
theorem identitySemanticPoint_models :
    identitySemanticPoint.source = model ∧ identitySemanticPoint.target = model := ⟨rfl, rfl⟩

/-- Its whole all-algebra family is the independently specified identity change. -/
theorem identitySemanticPoint_change :
    identitySemanticPoint.change.val.val = identityChange.val := rfl

/-- Original fixed-data semantics exclude the shifted Lawful model before any quotient point. -/
theorem no_shifted_source (p :
    MovingSemanticPoint validEquations validEquations quadraticBounds quadraticBounds fixedData) :
    p.source ≠ shiftedModel := by
  intro same
  have fixed := p.sourceFixed ℤ
  rw [same] at fixed
  exact shifted_actual_reduct_ne fixed

end SHIGURE.PolynomialRealizations.MovingSemanticBasicExamples
