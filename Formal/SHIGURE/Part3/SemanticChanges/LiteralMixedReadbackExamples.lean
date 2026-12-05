import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelReadback
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModelExamples

/-! # Actual fixed endpoint and noninjective H readback

Theorem 7.6 starts from an actual canonical mixed model, including its written
Laws. Its readout keeps the independently supplied partial-quantity endpoints
and the original first projection. An unchanged raw assembly with an empty
target domain cannot be such a model.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedReadbackExamples

open CategoryTheory LiteralMixed LiteralMixedLawExamples

/-- The independent source model used in the actual partial-quantity example. -/
private abbrev A := LiteralMixedPartialExamples.source
/-- The independent target retains the full domain and original observation. -/
private abbrev B := LiteralMixedPartialExamples.target true false id
/-- The original prescribed fixed Bool structure for the readback example. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The actual canonical comparison FixedModel, with its existing Law proof. -/
private abbrev C := LiteralMixedComparisonModelExamples.fixedModel

/-- Reading the actual comparison model retains the complete original source model. -/
theorem source_model : (readSource arrow D C).model = A.model :=
  LiteralMixedComparisonModelExamples.model_source

/-- The independently interpreted target model is also recovered in its entirety. -/
theorem target_model : (readTarget arrow D C).model = B.model :=
  LiteralMixedComparisonModelExamples.model_target

/-- Actual-symbol readback keeps every original first-projection value. -/
theorem projection_readout (x : Bool × Bool) :
    cast (right_carrier D A B
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom arrow) LiteralMixedPartialExamples.stateSort.val))
      (readVariableMaps arrow D C LiteralMixedPartialExamples.stateSort
        (cast (left_carrier D A B LiteralMixedPartialExamples.stateSort.val).symm x)) = x.1 :=
  readVariableMaps_assemble arrow D A B (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves LiteralMixedPartialExamples.stateSort x

/-- The read map is genuinely noninjective, so readback does not impose an isomorphism condition. -/
theorem projection_not_injective :
    ¬ Function.Injective (readVariableMaps arrow D C LiteralMixedPartialExamples.stateSort) := by
  intro injective
  have values :
      readVariableMaps arrow D C LiteralMixedPartialExamples.stateSort
          (cast (left_carrier D A B LiteralMixedPartialExamples.stateSort.val).symm (false, false)) =
        readVariableMaps arrow D C LiteralMixedPartialExamples.stateSort
          (cast (left_carrier D A B LiteralMixedPartialExamples.stateSort.val).symm (false, true)) := by
    apply (Equiv.cast (right_carrier D A B _)).injective
    simp only [Equiv.cast_apply]
    rw [projection_readout, projection_readout]
  have points := (Equiv.cast (left_carrier D A B LiteralMixedPartialExamples.stateSort.val).symm).injective
    (injective values)
  exact Bool.noConfusion (congrArg Prod.snd points)

/-- The failed domain Law excludes the bad raw assembly from the entire actual model type. -/
theorem no_empty_domain_model :
    ¬ ∃ M : Model (comparisonTheory LiteralMixedPartialExamples.endpointTheory
        LiteralMixedPartialExamples.endpointTheory arrow),
      M.obj = LiteralMixedPartialExamples.mixed false false id := by
  rintro ⟨M, same⟩
  apply LiteralMixedComparisonModelExamples.bad_domain_not_canonical
  rw [← same]
  exact M.property

end SHIGURE.SemanticChanges.LiteralMixedReadbackExamples
