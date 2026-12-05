import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEmptyLawExamples

/-! # Actual mixed-model readback with empty fixed data and empty carriers

Construction 7.5 and Theorem 7.6 retain whole independent endpoint models
when the fixed signature has no sorts, when the endpoint carriers are empty,
and when the endpoint signatures themselves have no sorts. The actual
canonical models and their original fixed-reduct proofs supply the inputs.

## Implementation notes

The readback API evaluates original mixed symbols, including empty-indexed
families. All carrier transports use its public carrier equalities; neither
endpoint inhabitation nor a chosen carrier element is required.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples

open CategoryTheory LiteralMixed LiteralMixedEmptyExamples LiteralMixedEmptyLawExamples

/-- The prescribed original structure on the empty fixed signature. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- The existing actual Bool comparison model with its whole original fixed reduct. -/
def boolFixedModel : ComparisonFixedModel oneSortArrow D :=
  ⟨boolComparisonModel, boolComparisonModel_fixed⟩

/-- Reading the source with empty fixed vocabulary recovers its entire original model. -/
theorem bool_source_model : (readSource oneSortArrow D boolFixedModel).model = boolEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact left_reduct oneSortArrow D boolEndpoint boolEndpoint boolMaps

/-- Reading the independent target recovers its whole model over the same empty fixed data. -/
theorem bool_target_model : (readTarget oneSortArrow D boolFixedModel).model = boolEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact right_reduct oneSortArrow D boolEndpoint boolEndpoint boolMaps

/-- The actual read map with empty fixed vocabulary retains every original Bool value. -/
theorem bool_readout (s : VariableSort oneSortTheory) (x : Bool) :
    cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s.val))
      (readVariableMaps oneSortArrow D boolFixedModel s
        (cast (left_carrier D boolEndpoint boolEndpoint s.val).symm x)) = boolMaps s x :=
  readVariableMaps_assemble oneSortArrow D boolEndpoint boolEndpoint boolMaps {
    total := fun n => PEmpty.elim n
    relation := fun r => PEmpty.elim r
    partialDomain := fun p => PEmpty.elim p
    partialValue := fun p => PEmpty.elim p
    quantity := fun q => PEmpty.elim q } s x

/-- The existing actual two-empty-carrier model with its full prescribed fixed reduct. -/
def emptyCarrierFixedModel : ComparisonFixedModel oneSortArrow D :=
  ⟨emptyCarrierComparisonModel, emptyCarrierComparisonModel_fixed⟩

/-- The actual read source recovers the entire empty-carrier endpoint model. -/
theorem emptyCarrier_source_model :
    (readSource oneSortArrow D emptyCarrierFixedModel).model = emptyCarrierEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact left_reduct oneSortArrow D emptyCarrierEndpoint emptyCarrierEndpoint emptyCarrierMaps

/-- The independent empty-carrier target is recovered as a whole model. -/
theorem emptyCarrier_target_model :
    (readTarget oneSortArrow D emptyCarrierFixedModel).model = emptyCarrierEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact right_reduct oneSortArrow D emptyCarrierEndpoint emptyCarrierEndpoint emptyCarrierMaps

/-- Actual-symbol readback recovers the original function on each empty carrier without selecting an element. -/
theorem emptyCarrier_readout (s : VariableSort oneSortTheory) (x : Empty) :
    cast (right_carrier D emptyCarrierEndpoint emptyCarrierEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s.val))
      (readVariableMaps oneSortArrow D emptyCarrierFixedModel s
        (cast (left_carrier D emptyCarrierEndpoint emptyCarrierEndpoint s.val).symm x)) =
      emptyCarrierMaps s x :=
  readVariableMaps_assemble oneSortArrow D emptyCarrierEndpoint emptyCarrierEndpoint emptyCarrierMaps {
    total := fun n => PEmpty.elim n
    relation := fun r => PEmpty.elim r
    partialDomain := fun p => PEmpty.elim p
    partialValue := fun p => PEmpty.elim p
    quantity := fun q => PEmpty.elim q } s x

/-- The actual canonical sort-free model with its original whole empty fixed structure. -/
def noSortFixedModel : ComparisonFixedModel noSortArrow D :=
  ⟨noSortComparisonModel, noSortComparisonModel_fixed⟩

/-- Even with no sorts, the source readout recovers the complete original model. -/
theorem noSort_source_model : (readSource noSortArrow D noSortFixedModel).model = noSortEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact left_reduct noSortArrow D noSortEndpoint noSortEndpoint noSortMaps

/-- Even with no sorts, the independent target model is read back in its entirety. -/
theorem noSort_target_model : (readTarget noSortArrow D noSortFixedModel).model = noSortEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact right_reduct noSortArrow D noSortEndpoint noSortEndpoint noSortMaps

/-- The readback formula retains the full empty-indexed raw family, with no chosen sort or carrier element. -/
theorem noSort_readout (s : VariableSort noSortTheory) (x : noSortEndpoint.model.obj.carrier s.val) :
    cast (right_carrier D noSortEndpoint noSortEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom noSortArrow) s.val))
      (readVariableMaps noSortArrow D noSortFixedModel s
        (cast (left_carrier D noSortEndpoint noSortEndpoint s.val).symm x)) = noSortMaps s x :=
  readVariableMaps_assemble noSortArrow D noSortEndpoint noSortEndpoint noSortMaps {
    total := fun n => PEmpty.elim n
    relation := fun r => PEmpty.elim r
    partialDomain := fun p => PEmpty.elim p
    partialValue := fun p => PEmpty.elim p
    quantity := fun q => PEmpty.elim q } s x

end SHIGURE.SemanticChanges.LiteralMixedEmptyReadbackExamples
