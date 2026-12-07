import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedMixedObservationExample

/-! # Equality of the two whole evaluations of the original mixed observation path -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedObservationExample

/-- Both whole evaluated components on the original observation path agree as isomorphisms. -/
theorem mixedPathsEvaluation_agrees :
    let evaluation := mixedPathsEvaluation
    evaluation.raw = evaluation.native :=
  ComponentEvaluation.agrees mixedPathsEvaluation

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.MixedObservationExample
