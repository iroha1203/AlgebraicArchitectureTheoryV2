import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedObjectEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedDistinctMapExamples

/-! # The whole object equivalence on independent partial and observation data

Theorem 7.6 is instantiated on the actual noninjective projection with a
proper partial domain. Whole fixed endpoints and the raw maps are retained
in both directions. The equivalence also distinguishes two lawful maps on
the same Bool endpoints, using their existing actual-symbol separation.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples

open CategoryTheory LiteralMixed LiteralMixedLawExamples

/-- The prescribed fixed Bool structure of the actual partial-quantity example. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The independently specified original source with proper partial domain. -/
private abbrev A := LiteralMixedPartialExamples.source
/-- The independently specified target with full domain and original observation. -/
private abbrev B := LiteralMixedPartialExamples.target true false id

/-- The original independent partial-quantity and observation data with its noninjective raw projection. -/
def originalData : ComparisonData arrow D :=
  ⟨A, B, LiteralMixedPartialExamples.rawH true false id,
    LiteralMixedComparisonModelExamples.canonical_preserves⟩

/-- The complete independent data is recovered after actual assembly and readback. -/
theorem originalData_roundtrip : readData arrow D (assembleData arrow D originalData) = originalData :=
  readData_assembleData arrow D originalData

/-- The complete actual mixed fixed model is recovered after independent-data readback and assembly. -/
theorem actualModel_roundtrip :
    assembleData arrow D (readData arrow D LiteralMixedComparisonModelExamples.fixedModel) =
      LiteralMixedComparisonModelExamples.fixedModel :=
  assembleData_readData arrow D LiteralMixedComparisonModelExamples.fixedModel

/-- The forward equivalence retains the entire originally supplied source fixed model. -/
theorem equivalence_source :
    (comparisonDataEquiv arrow D LiteralMixedComparisonModelExamples.fixedModel).source = A :=
  readSource_assemble arrow D A B (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves

/-- The forward equivalence retains the whole independent target fixed model. -/
theorem equivalence_target :
    (comparisonDataEquiv arrow D LiteralMixedComparisonModelExamples.fixedModel).target = B :=
  readTarget_assemble arrow D A B (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves

/-- The forward equivalence retains the entire original noninjective raw function family. -/
theorem equivalence_maps :
    HEq (comparisonDataEquiv arrow D LiteralMixedComparisonModelExamples.fixedModel).maps
      (LiteralMixedPartialExamples.rawH true false id) :=
  readVariableMaps_assemble_heq arrow D A B (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves

/-- Distinct lawful raw maps on exactly the same endpoints remain distinct under the whole equivalence. -/
theorem distinct_maps_remain_distinct :
    comparisonDataEquiv LiteralMixedEmptyExamples.oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
        (LiteralMixedDistinctMapExamples.fixedModel LiteralMixedDistinctMapExamples.rawHconstFalse) ≠
      comparisonDataEquiv LiteralMixedEmptyExamples.oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
        (LiteralMixedDistinctMapExamples.fixedModel LiteralMixedDistinctMapExamples.rawHconstTrue) := by
  intro same
  exact LiteralMixedDistinctMapExamples.fixed_models_ne
    ((comparisonDataEquiv _ _).injective same)

end SHIGURE.SemanticChanges.LiteralMixedObjectEquivalenceExamples
