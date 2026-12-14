import Formal.SHIGURE.Part3.SemanticChanges.TensorSharedVocabulary

/-! # Retained tensor names and typed identity expressions in Setting 7.1

## Implementation notes

The fixed signature is the entire Boolean signature. Restriction selects one name
of each kind. Both total operations and both quantities have the same nullary arity
with a retained output, so arity alone cannot distinguish the discarded names.
Using identities on the two sorts isolates the input shape obstruction to lifting
without introducing any operation or Law dependencies.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.ExpressionLiftExamples

/-- The ambient and selected presentations in Setting 7.1 use the same recipe.
Each family of constants has the indicated output sort and there are no Laws. -/
def constants {ι : Type} (s : ι) : Presentation ℚ where
  signature := {
    SortType := ι
    Total := ι
    Quantity := ι
    Rel := PEmpty
    Partial := PEmpty
    totalArity _ := ⟨[], s⟩
    quantityArity _ := ⟨[], s⟩
    relInputs := PEmpty.elim
    partialArity := PEmpty.elim }
  fullDomain := ⟨⟨PEmpty.elim⟩, ⟨PEmpty.elim⟩⟩
  LawName := PEmpty
  law := PEmpty.elim

/-- The identity inclusion makes the fixed vocabulary of Definition 2.2 available
in full before the context of Setting 7.1 is applied. -/
def allNames : Subsignature (constants false).signature (constants false).signature :=
  ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩

/-- Setting 7.1 selects the name false in each family. The two retained constants
land in the selected sort, giving the arity equalities by computation. -/
def keepFalse : Context (constants false) where
  selected := constants ()
  names := ⟨{
    onSort := fun _ => false
    onTotal := fun _ => false
    onQuantity := fun _ => false
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    totalArity := fun _ => rfl
    quantityArity := fun _ => rfl
    relInputs := fun r => nomatch r
    partialArity := fun p => nomatch p },
    (fun {_ _} _ => rfl), (fun {_ _} _ => rfl), (fun {r _} _ => nomatch r),
    (fun {p _} _ => nomatch p), (fun {_ _} _ => rfl)⟩
  lawName := PEmpty.elim
  injectiveLaw := fun {l _} _ => nomatch l
  law_eq := fun l => nomatch l

/-- In the chosen context of Setting 7.1 the sole sort maps to false. -/
theorem retained_sort_false_and_not_true :
    retainedSort (K := constants false) allNames keepFalse false ∧
      ¬ retainedSort (K := constants false) allNames keepFalse true :=
  ⟨⟨(), rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true h⟩

/-- Setting 7.1 distinguishes the total names even with identical result sorts. -/
theorem retained_total_false_and_not_true :
    retainedTotal (K := constants false) allNames keepFalse false ∧
      ¬ retainedTotal (K := constants false) allNames keepFalse true :=
  ⟨⟨(), rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true h⟩

/-- Setting 7.1 selects just one quantity among the two with the same arity. -/
theorem retained_quantity_false_and_not_true :
    retainedQuantity (K := constants false) allNames keepFalse false ∧
      ¬ retainedQuantity (K := constants false) allNames keepFalse true :=
  ⟨⟨(), rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true h⟩

/-- Setting 7.1 lifts the first identity literally. No selected input shape
renames to the sort of the second identity. -/
theorem expression_lift_id_false_and_not_true :
    ExpressionLift keepFalse (.id (.sort false)) ∧
      ¬ ExpressionLift keepFalse (.id (.sort true)) := by
  refine ⟨⟨.sort (), .sort (), .id _, rfl, rfl, HEq.rfl⟩, ?_⟩
  rintro ⟨X, _, _, hX, _, _⟩
  cases X <;> cases hX

end SHIGURE.SemanticChanges.TensorTheory.ExpressionLiftExamples
