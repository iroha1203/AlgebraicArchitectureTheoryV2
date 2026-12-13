import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedPathObservationFixture

/-! # An actual Copying index arrow and the rejected shared-name triangle -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.SharedTheoryArrowExamples

open CategoryTheory SetTheory DeclarationContext CopyingTheory
open NativeSetFixedTheory (ObservationSort)
open NativeSetFixedTheory.ObservationExamples (values)
open ObservationFixture (presentation declarations selectedTheory)

/-- The two indices connected by the original chosen theory arrow. -/
abbrev Index := Fin 2

/-- The two indices carry the existing unary observation presentation and its
original identity representatives and chosen derivations. -/
def chosen : ChosenInterpretations Index where
  presentation _ := presentation
  rep _ := ObservationFixture.chosen.rep (𝟙 ObservationFixture.point)
  unit _ := ObservationFixture.chosen.unit ObservationFixture.point
  composition _ _ :=
    ObservationFixture.chosen.composition (𝟙 ObservationFixture.point) (𝟙 ObservationFixture.point)
  identificationIndex := Empty
  identificationSource n := nomatch n
  identificationTarget n := nomatch n
  identificationLeft n := nomatch n
  identificationRight n := nomatch n
  identification n := nomatch n

/-- Both endpoints use the original full declaration context, with the
same previously supported unit and compositor derivations. -/
def ctx : chosen.ClosedContextFamily :=
  ⟨fun _ => declarations, {
    representative := fun _ => ObservationFixture.ctx.property.representative (𝟙 ObservationFixture.point)
    unit := fun _ => ObservationFixture.ctx.property.unit ObservationFixture.point
    composition := fun _ _ => ObservationFixture.ctx.property.composition
      (𝟙 ObservationFixture.point) (𝟙 ObservationFixture.point)
    identificationLeft := fun n => nomatch n
    identificationRight := fun n => nomatch n
    identification := fun n => nomatch n }⟩

/-- The original index arrow between the two distinct chosen vertices. -/
abbrev jump : (0 : Index) ⟶ 1 := homOfLE (by decide)

/-- The jump acts through an identity index, isolating the effect of changing the shared names in
the Construction 7.5 test. -/
private theorem jumpTheory :
    (chosen.restrictedTheoryFunctor ctx.val ctx.property).map jump = 𝟙 selectedTheory := by
  let T := ObservationFixture.chosen.restrictedTheoryFunctor
    ObservationFixture.ctx.val ObservationFixture.ctx.property
  change T.map (𝟙 ObservationFixture.point) = 𝟙 selectedTheory
  exact T.map_id ObservationFixture.point

/-- Both vertices retain the original shared value declaration. -/
abbrev matched : SharedNames chosen ctx values :=
  fun _ => ObservationFixture.names ObservationFixture.point

/-- The same genuine index arrow preserves the shared quotient triangle when
the two names agree. -/
theorem jump_fixes_shared : SharedTheoryArrow chosen matched jump := by
  change (matched 0).val.ambientHom ≫
    (chosen.restrictedTheoryFunctor ctx.val ctx.property).map jump = (matched 1).val.ambientHom
  rw [jumpTheory]
  exact CategoryTheory.Category.comp_id ((matched 0).val.ambientHom)

/-- Send the value name to the state sort at the second index to violate the shared triangle of
Construction 7.5. -/
private def stateNames : Subsignature values selectedTheory.signature where
  val := {
    onSort := fun _ => (ObservationFixture.selectedObservation true).names.onSort ObservationSort.state
    onTotal := PEmpty.elim
    onRel := PEmpty.elim
    onPartial := PEmpty.elim
    onQuantity := PEmpty.elim
    totalArity n := nomatch n
    relInputs n := nomatch n
    partialArity n := nomatch n
    quantityArity n := nomatch n }
  property := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    all_goals intro n
    all_goals exact PEmpty.elim n

/-- Change only the target endpoint's selected shared declaration to the
original state sort, using the same one-sort shared vocabulary. -/
abbrev mismatched : SharedNames chosen ctx values :=
  fun i => Fin.cases (matched 0) (fun _ => stateNames) i

/-- The whole actual theory action rejects this shared triangle in the
quotient: its two inclusion arrows already differ on the original sort. -/
theorem jump_rejects_shared : ¬ SharedTheoryArrow chosen mismatched jump := by
  intro kept
  change (mismatched 0).val.ambientHom ≫
    (chosen.restrictedTheoryFunctor ctx.val ctx.property).map jump = (mismatched 1).val.ambientHom at kept
  rw [jumpTheory] at kept
  let left : values.emptyTheory ⟶ selectedTheory := (mismatched 0).val.ambientHom
  have equal : left = (mismatched 1).val.ambientHom :=
    (CategoryTheory.Category.comp_id left).symm.trans kept
  dsimp only [left] at equal
  have sorts := congrArg Theory.sortMap equal
  rw [SignatureNames.ambientHom_sortMap, SignatureNames.ambientHom_sortMap] at sorts
  have different := congrArg Subtype.val (congrFun sorts ())
  change true = false at different
  exact Bool.false_ne_true different.symm

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers.SharedTheoryArrowExamples
