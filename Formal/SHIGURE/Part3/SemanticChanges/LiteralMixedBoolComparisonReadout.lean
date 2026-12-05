import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedBoolComparisonMaps

/-! # Original endpoint readout and a failed comparison pair

The actual comparison isomorphism from constant false to constant true reads
as the original source identity and target negation. Conversely, no actual
mixed arrow between these models can read as target identity; in particular
the pair of two identities cannot lift. The H square supplies the contradiction.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedBoolComparisonReadout

open CategoryTheory LiteralMixed LiteralMixedEmptyExamples LiteralMixedBoolComparisonMaps

/-- The original empty fixed structure of both independent endpoint models. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- The actual comparison reads as source identity at every original source value. -/
theorem source_map_identity (c : Bool) (s : Unit)
    (x : (readSource oneSortArrow D (model c)).model.obj.carrier s) :
    (readSourceMap oneSortArrow D (flipHom c)).modelHom.hom.onSort s x = x := by
  rw [readSourceMap_apply, flipHom_apply]
  exact carrierFlip_left s x

/-- The independent target readout is exactly Bool negation at every original target value. -/
theorem target_map_negation (c : Bool) (s : Unit)
    (x : (readTarget oneSortArrow D (model c)).model.obj.carrier s) :
    cast (right_carrier D boolEndpoint boolEndpoint s)
        ((readTargetMap oneSortArrow D (flipHom c)).modelHom.hom.onSort s x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) := by
  rw [readTargetMap_apply, flipHom_apply]
  exact carrierFlip_right s x

/-- The original added maps are noninjective, even though the actual comparison of their mixed models is an isomorphism. -/
theorem raw_not_injective (c : Bool) : ¬ Function.Injective (raw c variableSort) := by
  intro injective
  have same : (false : Bool) = true := injective rfl
  exact Bool.noConfusion same

/-- Target identity cannot compare the two actual mixed models, so the candidate pair of two endpoint identities has no lift. -/
theorem no_identity_target :
    ¬ ∃ g : FixedModel.Hom (model false) (model true),
      ∀ (s : Unit) (x : (readTarget oneSortArrow D (model false)).model.obj.carrier s),
        cast (right_carrier D boolEndpoint boolEndpoint s)
            ((readTargetMap oneSortArrow D g).modelHom.hom.onSort s x) =
          cast (right_carrier D boolEndpoint boolEndpoint s) x := by
  rintro ⟨g, identity⟩
  let x : (readSource oneSortArrow D (model false)).model.obj.carrier variableSort.val :=
    cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm true
  have square := readVariableMaps_comm oneSortArrow D g variableSort x
  have native := congrArg
    (fun y => cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val)) y) square
  dsimp only at native
  erw [read_map_constant] at native
  erw [identity] at native
  erw [read_map_constant] at native
  exact Bool.noConfusion native

end SHIGURE.SemanticChanges.LiteralMixedBoolComparisonReadout
