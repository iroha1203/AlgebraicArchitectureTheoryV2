import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairRoundtrips
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFunctorExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNonliteralReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEmptyReadbackExamples

/-! # Independent identity comparisons on the original nonempty and empty models

Theorem 7.6 assembles original endpoint identity pairs directly. The
construction is instantiated on the proper-partial-domain/observation
model, a nonliteral fixed-zero interpretation and actual empty carriers.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Comparison API: the independent original endpoint identities supply their actual semantic square. -/
def independentIdentityPair (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (comparisonFunctor f D).obj C ⟶ (comparisonFunctor f D).obj C :=
  ⟨𝟙 (readSource f D C), 𝟙 (readTarget f D C), by
    change 𝟙 (readSource f D C) ≫ comparisonStateHom f D C =
      comparisonStateHom f D C ≫ (ClosedFixedTheory.pullback D f).map (𝟙 (readTarget f D C))
    simp only [Category.id_comp, Functor.map_id, Category.comp_id]⟩

/-- Theorem 7.6 API: assembling the independent endpoint identity pair yields the entire original mixed identity arrow. -/
theorem assemble_independentIdentityPair (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) : assembleCommaHom f D (independentIdentityPair f D C) = 𝟙 C := by
  apply comparisonFunctor_map_injective f D
  rw [comparisonFunctor_map_assembleCommaHom, Functor.map_id]
  rfl

/-- Identity-comparison API retains every original mixed carrier value, including all shared components. -/
theorem assemble_independentIdentityPair_apply (f : P ⟶ Q) (D : Structure K)
    (C : ComparisonFixedModel f D) (s : SortName P Q) (x : C.model.obj.carrier s) :
    (assembleCommaHom f D (independentIdentityPair f D C)).modelHom.hom.onSort s x = x := by
  rw [assemble_independentIdentityPair]
  rfl

end SHIGURE.SemanticChanges.LiteralMixed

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
