import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModels
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEmptyExamples

/-! # Actual comparison models with empty sorts and empty carriers

Construction 7.5 uses the independently supplied raw structures from
`LiteralMixedEmptyExamples`. Their source primitive families are empty, so
all five primitive conditions hold for the canonical representative by
elimination of the primitive name, without choosing carrier elements.

## Implementation notes

The one-sort constructor accepts arbitrary independent endpoints and raw
functions; Bool and Empty are its two instances. The actual comparison Law
satisfaction is obtained from the general Law equivalence. All displayed
readouts concern those actual models and their whole underlying structures.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedEmptyLawExamples

open CategoryTheory LiteralMixed LiteralMixedEmptyExamples

/-- Constructor API for arbitrary independent one-sort endpoints and their raw
maps: every primitive condition follows from its empty original name family. -/
def oneSortComparisonModel
    (A B : oneSortTheory.fixedModels ClosedFixedTheoryEmptyExamples.emptyData)
    (H : VariableMaps oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData A B) :
    Model (comparisonTheory oneSortTheory oneSortTheory oneSortArrow) :=
  assembleComparisonModel oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData A B H {
    total := fun n => PEmpty.elim n
    relation := fun r => PEmpty.elim r
    partialDomain := fun p => PEmpty.elim p
    partialValue := fun p => PEmpty.elim p
    quantity := fun q => PEmpty.elim q }

/-- Whole-object API for the constructor: the endpoints and raw maps are
exactly the originally supplied data of the actual mixed structure. -/
theorem oneSortComparisonModel_obj
    (A B : oneSortTheory.fixedModels ClosedFixedTheoryEmptyExamples.emptyData)
    (H : VariableMaps oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData A B) :
    (oneSortComparisonModel A B H).obj =
      assembleStructure oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData A B H := rfl

/-- The original Bool endpoints and constant-false raw map satisfy every actual
canonical comparison Law, independently of its chosen representative. -/
def boolComparisonModel : Model (comparisonTheory oneSortTheory oneSortTheory oneSortArrow) :=
  oneSortComparisonModel boolEndpoint boolEndpoint boolMaps

/-- Whole-object readout recovers the existing Bool mixed structure. -/
theorem boolComparisonModel_obj : boolComparisonModel.obj = boolMixed := rfl

/-- The actual model's added symbol sends the original true input to false. -/
theorem boolComparisonModel_map_true :
    cast (right_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
      (boolComparisonModel.obj.total (.inr variableSort) boolTrueInput) = false :=
  boolMixed_map_true

/-- The actual model keeps the nonidentity behavior of the independently given map. -/
theorem boolComparisonModel_map_true_ne_true :
    cast (right_carrier ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
      (boolComparisonModel.obj.total (.inr variableSort) boolTrueInput) ≠ true :=
  boolMixed_map_true_ne_true

/-- The Bool model has the original whole prescribed empty fixed reduct. -/
theorem boolComparisonModel_fixed :
    (sharedNames oneSortTheory oneSortTheory oneSortArrow).val.restrict boolComparisonModel.obj =
      ClosedFixedTheoryEmptyExamples.emptyData :=
  shared_reduct oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData boolEndpoint boolEndpoint boolMaps

/-- The original empty-carrier endpoints also satisfy every actual canonical
comparison Law using their given raw functions on Empty. -/
def emptyCarrierComparisonModel : Model (comparisonTheory oneSortTheory oneSortTheory oneSortArrow) :=
  oneSortComparisonModel emptyCarrierEndpoint emptyCarrierEndpoint emptyCarrierMaps

/-- Whole-object readout recovers the existing mixed structure with empty carriers. -/
theorem emptyCarrierComparisonModel_obj : emptyCarrierComparisonModel.obj = emptyCarrierMixed := rfl

/-- Reading the actual model's source carrier gives the original Empty type. -/
theorem emptyCarrierComparisonModel_left_carrier :
    emptyCarrierComparisonModel.obj.carrier (leftSort oneSortTheory oneSortTheory ()) = Empty :=
  emptyCarrierMixed_left_carrier

/-- Reading its distinct target sort independently also gives the original Empty type. -/
theorem emptyCarrierComparisonModel_right_carrier :
    emptyCarrierComparisonModel.obj.carrier (rightSort oneSortTheory oneSortTheory ()) = Empty :=
  emptyCarrierMixed_right_carrier

/-- The empty-carrier actual model retains the full original fixed reduct. -/
theorem emptyCarrierComparisonModel_fixed :
    (sharedNames oneSortTheory oneSortTheory oneSortArrow).val.restrict
        emptyCarrierComparisonModel.obj = ClosedFixedTheoryEmptyExamples.emptyData :=
  shared_reduct oneSortArrow ClosedFixedTheoryEmptyExamples.emptyData
    emptyCarrierEndpoint emptyCarrierEndpoint emptyCarrierMaps

/-- The original sort-free raw structure satisfies every actual canonical
comparison Law; all five conditions eliminate empty original primitive names. -/
def noSortComparisonModel : Model (comparisonTheory noSortTheory noSortTheory noSortArrow) :=
  assembleComparisonModel noSortArrow ClosedFixedTheoryEmptyExamples.emptyData
    noSortEndpoint noSortEndpoint noSortMaps {
      total := fun n => PEmpty.elim n
      relation := fun r => PEmpty.elim r
      partialDomain := fun p => PEmpty.elim p
      partialValue := fun p => PEmpty.elim p
      quantity := fun q => PEmpty.elim q }

/-- Whole-object readout recovers the existing original sort-free mixed structure. -/
theorem noSortComparisonModel_obj : noSortComparisonModel.obj = noSortMixed := rfl

/-- The actual comparison model is formed over the original empty mixed sort family. -/
theorem noSortComparisonModel_sort_isEmpty :
    IsEmpty (comparisonTheory noSortTheory noSortTheory noSortArrow).signature.SortType :=
  noSortMixed_sort_isEmpty

/-- The sort-free actual model retains the original entire empty fixed structure. -/
theorem noSortComparisonModel_fixed :
    (sharedNames noSortTheory noSortTheory noSortArrow).val.restrict noSortComparisonModel.obj =
      ClosedFixedTheoryEmptyExamples.emptyData :=
  shared_reduct noSortArrow ClosedFixedTheoryEmptyExamples.emptyData noSortEndpoint noSortEndpoint noSortMaps

end SHIGURE.SemanticChanges.LiteralMixedEmptyLawExamples
