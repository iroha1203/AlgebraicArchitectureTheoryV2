import Formal.SHIGURE.Part3.SemanticChanges.TensorChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples

/-! # Nonempty chosen identifications and their actual rational tensor states

The original identification index is Unit. Its two representatives, all unit
and composition trees, and the retained contexts stay fixed. Replacing only
the identification's required Law name changes membership in the full context
subtype. The positive context carries the existing rational tensor model with
its designated constant equal to one, in the native model and total categories.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.ChosenContextExamples

open PredicateExamples

/-- Compare the very same representative using the indicated original required
Law leaf on its sole total primitive. -/
def identificationComparison (name : Bool) :
    ComparisonWitness (representative false) (representative false) where
  sorts := rfl
  total f := by
    cases f
    exact ⟨.required name, Valid.required (P := theory) name⟩
  quantity q := nomatch q

/-- One original identification at the sole index, with both endpoints and both
representatives fixed independently of its chosen proof tree. -/
def identifications (name : Bool) : ChosenIdentifications (choices false false) where
  Index := Unit
  source _ := ⟨()⟩
  target _ := ⟨()⟩
  left _ := representative false
  right _ := representative false
  witness _ := identificationComparison name

/-- The original identification index has its explicit inhabitant. -/
theorem original_identification_nonempty (name : Bool) :
    Nonempty (identifications name).Index := ⟨()⟩

/-- Both choices of the identification tree use the same retained context family. -/
def retainedFamily : ∀ i, Context ((choices false false).presentation i) :=
  fun _ => keep false

/-- The required false leaf is supported in the retained context; the existing
public comparison-support test applies to the identical primitive tree. -/
theorem identification_supported :
    ComparisonSupported (identificationComparison false) (keep false) (keep false) := by
  constructor
  · intro f
    cases f
    exact comparison_supported_detects_chosen_law.1.total ()
  · intro q
    nomatch q

/-- Changing just the original identification's leaf to true violates support,
even though its two programs still agree and the remaining named Law is identical. -/
theorem other_identification_unsupported :
    ¬ ComparisonSupported (identificationComparison true) (keep false) (keep false) := by
  intro h
  apply comparison_supported_detects_chosen_law.2
  constructor
  · intro f
    cases f
    exact h.total ()
  · intro q
    nomatch q

/-- The concrete positive family belongs to the actual full chosen-context subtype,
including its original nonempty identification family. -/
def retainedContext : ChosenContextFamily (identifications false) :=
  ⟨retainedFamily, closed_detects_unit_and_composition.1, fun _ =>
    ⟨supported_detects_chosen_law.1, supported_detects_chosen_law.1,
      identification_supported⟩⟩

/-- Actual subtype membership changes when only the chosen original identification
tree changes. Unit and composition closure is already discharged by the same family. -/
theorem admissibility_detects_original_identification :
    Nonempty {U : ChosenContextFamily (identifications false) // U.val = retainedFamily} ∧
      ¬ Nonempty {U : ChosenContextFamily (identifications true) // U.val = retainedFamily} := by
  refine ⟨⟨⟨retainedContext, rfl⟩⟩, ?_⟩
  rintro ⟨⟨U, same⟩⟩
  have support := (U.property.2 ()).2.2
  rw [same] at support
  exact other_identification_unsupported support

/-- The rational field as an actual coefficient object in the native family. -/
def scalars : CommAlgCat ℚ := CommAlgCat.of ℚ ℚ

/-- The selected theory uses the actual rational carriers and nullary operation
of the existing model. Each retained Law is proved by its original Law proof. -/
def selectedTensorModel : Models (keep false).selected scalars where
  obj := rationalModel.obj
  property _ := rationalModel.property false

/-- The selected model is an object of the actual native model row at the
positive full context, rather than a separate truth-valued example. -/
def nativeState : (chosenModels (identifications false) retainedContext scalars).obj
    (Opposite.op (⟨()⟩ : Discrete Unit)) := selectedTensorModel

/-- The same concrete native state inhabits the full coefficient family's fiber. -/
def coefficientState :
    (chosenFullCoefficientFamily (identifications false) retainedContext).fiber scalars
      (⟨()⟩ : Discrete Unit) := selectedTensorModel

/-- The original index and actual rational model form an object of the existing
native total category. -/
def totalState : TotalCategory
    (chosenModels (identifications false) retainedContext scalars).toPseudoFunctor' where
  base := ⟨()⟩
  fiber := nativeState

/-- Reading the designated nullary constant from the native total state gives
one and distinguishes it from zero. -/
theorem totalState_designates_one :
    totalState.fiber.obj.designated () rfl = (1 : ℚ) ∧
      totalState.fiber.obj.designated () rfl ≠ (0 : ℚ) :=
  rationalModel_designates_one

end SHIGURE.SemanticChanges.TensorTheory.ChosenContextExamples
