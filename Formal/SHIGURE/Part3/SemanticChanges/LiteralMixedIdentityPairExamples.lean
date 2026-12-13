import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedIdentityPair
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFunctorExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNonliteralReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEmptyReadbackExamples

/-! # Independent identity comparisons on the original nonempty and empty models

Theorem 7.6 assembles original endpoint identity pairs directly. The
construction is instantiated on the proper-partial-domain/observation
model, a nonliteral fixed-zero interpretation and actual empty carriers.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedIdentityPairExamples
open CategoryTheory LiteralMixed

/-- The independently assembled comparison of the actual proper-partial-domain/observation model. -/
def partialComparison : FixedModel.Hom LiteralMixedComparisonModelExamples.fixedModel
    LiteralMixedComparisonModelExamples.fixedModel :=
  assembleCommaHom LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
    (independentIdentityPair LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
      LiteralMixedComparisonModelExamples.fixedModel)

/-- Whole proper-partial and observation comparison: both independent endpoint identities recover the actual mixed identity. -/
theorem partialComparison_eq : partialComparison = 𝟙 LiteralMixedComparisonModelExamples.fixedModel :=
  assemble_independentIdentityPair _ _ _

/-- The whole source remains the independently given original model with its proper partial domain. -/
theorem partial_source_original :
    readSource LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
      LiteralMixedComparisonModelExamples.fixedModel = LiteralMixedPartialExamples.source :=
  LiteralMixedEndpointFunctorExamples.partial_source_functor_obj

/-- The independent target retains all original observation and partial-quantity data. -/
theorem partial_target_original :
    readTarget LiteralMixedLawExamples.arrow NameOnlyBasicExamples.fixedData
      LiteralMixedComparisonModelExamples.fixedModel = LiteralMixedPartialExamples.target true false id :=
  LiteralMixedEndpointFunctorExamples.partial_target_functor_obj

/-- Every original input of the actual partial/observation model survives the constructed comparison. -/
theorem partialComparison_apply
    (s : SortName LiteralMixedPartialExamples.endpointTheory LiteralMixedPartialExamples.endpointTheory)
    (x : LiteralMixedComparisonModelExamples.fixedModel.model.obj.carrier s) :
    partialComparison.modelHom.hom.onSort s x = x := by
  rw [partialComparison_eq]
  rfl

/-- A nonliteral fixed-zero interpretation also admits the independent endpoint pair without an extra literalness assumption. -/
theorem nonliteral_comparison :
    assembleCommaHom LiteralMixedNonliteralLawExamples.arrow NameOnlyBasicExamples.fixedData
      (independentIdentityPair LiteralMixedNonliteralLawExamples.arrow NameOnlyBasicExamples.fixedData
        LiteralMixedNonliteralReadbackExamples.fixedModel) =
      𝟙 LiteralMixedNonliteralReadbackExamples.fixedModel :=
  assemble_independentIdentityPair _ _ _

/-- Actual empty source and target carriers support whole comparison assembly without a chosen element. -/
theorem empty_carrier_comparison :
    assembleCommaHom LiteralMixedEmptyExamples.oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
      (independentIdentityPair LiteralMixedEmptyExamples.oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
        LiteralMixedEmptyReadbackExamples.emptyCarrierFixedModel) =
      𝟙 LiteralMixedEmptyReadbackExamples.emptyCarrierFixedModel :=
  assemble_independentIdentityPair _ _ _

/-- Actual sort-free endpoints support whole comparison assembly without a chosen sort. -/
theorem no_sort_comparison :
    assembleCommaHom LiteralMixedEmptyExamples.noSortArrow ClosedFixedTheoryEmptyExamples.emptyData
      (independentIdentityPair LiteralMixedEmptyExamples.noSortArrow ClosedFixedTheoryEmptyExamples.emptyData
        LiteralMixedEmptyReadbackExamples.noSortFixedModel) =
      𝟙 LiteralMixedEmptyReadbackExamples.noSortFixedModel :=
  assemble_independentIdentityPair _ _ _

end SHIGURE.SemanticChanges.LiteralMixedIdentityPairExamples
