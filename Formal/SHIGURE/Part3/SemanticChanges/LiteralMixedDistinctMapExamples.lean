import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEmptyLawExamples

/-! # Distinct original raw maps yield distinct actual mixed models

Construction 7.5 and Theorem 7.6 retain both constant Bool maps over exactly
the same independently supplied endpoints. Reading each actual canonical
model retains its original raw map; the two actual-symbol readouts differ.

## Implementation notes

The source primitive families are empty, so their preservation conditions
are discharged by elimination. The general actual-Law constructor supplies
Law satisfaction. The examples test map recovery by different original Bool
values, while leaving the independently given endpoint models unchanged.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples

open CategoryTheory LiteralMixed LiteralMixedEmptyExamples LiteralMixedEmptyLawExamples

/-- The prescribed original structure on the empty fixed signature. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- Any raw map on these endpoints preserves primitives because each original primitive-name family is empty. -/
private theorem oneSort_preserves
    (H : VariableMaps oneSortArrow D boolEndpoint boolEndpoint) :
    PrimitivePreserves (representative oneSortArrow) boolEndpoint.model boolEndpoint.model
      (completeH oneSortArrow D boolEndpoint boolEndpoint H) := {
  total := fun n => PEmpty.elim n
  relation := fun r => PEmpty.elim r
  partialDomain := fun p => PEmpty.elim p
  partialValue := fun p => PEmpty.elim p
  quantity := fun q => PEmpty.elim q }

/-- The actual canonical fixed mixed model for an arbitrary original raw Bool map. -/
def fixedModel (H : VariableMaps oneSortArrow D boolEndpoint boolEndpoint) :
    ComparisonFixedModel oneSortArrow D :=
  ⟨oneSortComparisonModel boolEndpoint boolEndpoint H,
    shared_reduct oneSortArrow D boolEndpoint boolEndpoint H⟩

/-- Source API: every such actual model reads back the whole original source model. -/
theorem source_model (H : VariableMaps oneSortArrow D boolEndpoint boolEndpoint) :
    (readSource oneSortArrow D (fixedModel H)).model = boolEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact left_reduct oneSortArrow D boolEndpoint boolEndpoint H

/-- Target API: every such actual model independently retains the whole original target model. -/
theorem target_model (H : VariableMaps oneSortArrow D boolEndpoint boolEndpoint) :
    (readTarget oneSortArrow D (fixedModel H)).model = boolEndpoint.model := by
  apply ObjectProperty.FullSubcategory.ext
  exact right_reduct oneSortArrow D boolEndpoint boolEndpoint H

/-- Theorem 7.6 readback recovers any original raw Bool map at every variable sort and original input. -/
theorem readout (H : VariableMaps oneSortArrow D boolEndpoint boolEndpoint)
    (s : VariableSort oneSortTheory) (x : Bool) :
    cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s.val))
      (readVariableMaps oneSortArrow D (fixedModel H) s
        (cast (left_carrier D boolEndpoint boolEndpoint s.val).symm x)) = H s x :=
  readVariableMaps_assemble oneSortArrow D boolEndpoint boolEndpoint H (oneSort_preserves H) s x

/-- The first original raw family is the constant-false map on the independently given Bool endpoints. -/
def rawHconstFalse : VariableMaps oneSortArrow D boolEndpoint boolEndpoint := fun _ _ => false

/-- The other original raw family is the constant-true map on the very same independent Bool endpoints. -/
def rawHconstTrue : VariableMaps oneSortArrow D boolEndpoint boolEndpoint := fun _ _ => true

/-- Actual-symbol readback of the first actual model yields the original false value. -/
theorem read_false (x : Bool) :
    cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
      (readVariableMaps oneSortArrow D (fixedModel rawHconstFalse) variableSort
        (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm x)) = false :=
  readout rawHconstFalse variableSort x

/-- Actual-symbol readback of the other actual model yields the original true value. -/
theorem read_true (x : Bool) :
    cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
      (readVariableMaps oneSortArrow D (fixedModel rawHconstTrue) variableSort
        (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm x)) = true :=
  readout rawHconstTrue variableSort x

/-- The original supplied raw families already differ at an actual Bool input. -/
theorem raw_maps_ne : rawHconstFalse ≠ rawHconstTrue := by
  intro same
  have values : false = true := congrFun (congrFun same variableSort) true
  exact Bool.noConfusion values

/-- Reading actual mixed symbols distinguishes the two raw families on the same endpoints. -/
theorem read_maps_ne :
    readVariableMaps oneSortArrow D (fixedModel rawHconstFalse) ≠
      readVariableMaps oneSortArrow D (fixedModel rawHconstTrue) := by
  intro same
  have values := congrFun (congrFun same variableSort)
    (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm true)
  have impossible : false = true := by
    calc
      false = cast (right_carrier D boolEndpoint boolEndpoint
          (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
          (readVariableMaps oneSortArrow D (fixedModel rawHconstFalse) variableSort
            (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm true)) :=
        (read_false true).symm
      _ = cast (right_carrier D boolEndpoint boolEndpoint
          (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))
          (readVariableMaps oneSortArrow D (fixedModel rawHconstTrue) variableSort
            (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm true)) :=
        congrArg _ values
      _ = true := read_true true
  exact Bool.noConfusion impossible

/-- The two actual canonical fixed models themselves differ, since their original-symbol readouts differ. -/
theorem fixed_models_ne : fixedModel rawHconstFalse ≠ fixedModel rawHconstTrue := by
  intro same
  have maps : HEq (readVariableMaps oneSortArrow D (fixedModel rawHconstFalse))
      (readVariableMaps oneSortArrow D (fixedModel rawHconstTrue)) := by
    rw [same]
  exact read_maps_ne (eq_of_heq maps)

end SHIGURE.SemanticChanges.LiteralMixedDistinctMapExamples
