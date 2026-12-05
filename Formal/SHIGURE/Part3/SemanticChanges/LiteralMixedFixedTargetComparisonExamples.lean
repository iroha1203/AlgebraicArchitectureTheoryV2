import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairRoundtrips
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedTargetHomExamples

/-! # Independent nontrivial comparisons into a fixed target

Theorem 7.6 assembles the independently supplied second-coordinate flip on
Bool × Bool and identity on the fixed Bool target. The original first
projection H is preserved at every input, although H is noninjective.

## Implementation notes

The source carrier function is defined in the original native carriers and
conjugated by the existing carrier equalities. Empty primitive families give
all structure-map preservation equations. The actual quotient-pullback square
is proved before forming the comma morphism or constructing a mixed arrow.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixedFixedTargetComparisonExamples

open CategoryTheory LiteralMixed LiteralMixedFixedTargetExamples

/-- The prescribed Bool structure used by the original independent endpoints. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.boolStructure

/-- The existing comparison model retains the original first-projection H. -/
private abbrev C := LiteralMixedFixedTargetReadbackExamples.fixedModel

/-- Native source maps fix the fixed false sort and flip only the second variable coordinate. -/
private def secondFlip : (s : Bool) → sourceCarrier s → sourceCarrier s
  | false => id
  | true => fun x => (x.1, !x.2)

/-- Independently supplied actual source FixedHom; fixed carrier identities follow from the original casts. -/
def sourceFlip : FixedModel.Hom (readSource collapseArrow D C) (readSource collapseArrow D C) :=
  FixedModel.Hom.mk (ObjectProperty.homMk {
    onSort := fun s x => cast (left_carrier D source target s).symm
      (secondFlip s (cast (left_carrier D source target s) x))
    total_comm := fun n => PEmpty.elim n
    relation_mem := fun n => PEmpty.elim n
    partial_mem := fun n => PEmpty.elim n
    partial_comm := fun n => PEmpty.elim n
    quantity_comm := fun n => PEmpty.elim n }) (by
    intro k x
    cases k
    change cast (left_carrier D source target false).symm
      (cast (left_carrier D source target false) x) = cast _ x
    simp only [cast_cast, cast_eq])

/-- Independently supplied actual target FixedHom, identity on the original fixed Bool target. -/
def targetIdentity : FixedModel.Hom (readTarget collapseArrow D C) (readTarget collapseArrow D C) :=
  FixedModel.Hom.mk (ObjectProperty.homMk {
    onSort := fun _ x => x
    total_comm := fun n => PEmpty.elim n
    relation_mem := fun n => PEmpty.elim n
    partial_mem := fun n => PEmpty.elim n
    partial_comm := fun n => PEmpty.elim n
    quantity_comm := fun n => PEmpty.elim n }) (by
    intro k x
    simp only [cast_eq]
    rfl)

/-- Source-map API: all original native values use the explicitly supplied second-coordinate flip. -/
private theorem sourceFlip_apply (s : Bool) (x : sourceCarrier s) :
    cast (left_carrier D source target s)
      (sourceFlip.modelHom.hom.onSort s (cast (left_carrier D source target s).symm x)) =
        secondFlip s x := by
  change cast (left_carrier D source target s)
    (cast (left_carrier D source target s).symm
      (secondFlip s (cast (left_carrier D source target s)
        (cast (left_carrier D source target s).symm x)))) = _
  simp only [cast_cast, cast_eq]

/-- Target-map API: every original target value is fixed by the independently supplied map. -/
theorem targetIdentity_apply (s : Unit) (x : (readTarget collapseArrow D C).model.obj.carrier s) :
    targetIdentity.modelHom.hom.onSort s x = x := rfl

/-- The original first projection is preserved on every native variable input by the independent source flip. -/
private theorem projection_flip_square (x : Bool × Bool) :
    readVariableMaps collapseArrow D C variableSort
        (sourceFlip.modelHom.hom.onSort true
          (cast (left_carrier D source target true).symm x)) =
      readVariableMaps collapseArrow D C variableSort
        (cast (left_carrier D source target true).symm x) := by
  change readVariableMaps collapseArrow D C variableSort
      (cast (left_carrier D source target true).symm
        (secondFlip true (cast (left_carrier D source target true)
          (cast (left_carrier D source target true).symm x)))) = _
  simp only [cast_cast, cast_eq]
  apply (Equiv.cast (right_carrier D source target
    (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom collapseArrow) variableSort.val))).injective
  simp only [Equiv.cast_apply]
  rw [LiteralMixedFixedTargetReadbackExamples.projection_readout,
    LiteralMixedFixedTargetReadbackExamples.projection_readout]
  rfl

/-- The independent original endpoint pair satisfies the actual quotient-pullback square at every original point. -/
theorem pair_square :
    sourceFlip ≫ comparisonStateHom collapseArrow D C =
      comparisonStateHom collapseArrow D C ≫
        (ClosedFixedTheory.pullback D collapseArrow).map targetIdentity := by
  apply FixedModel.Hom.ext_variable
  intro s nonfixed x
  cases s with
  | false => exact False.elim (nonfixed ⟨(), rfl⟩)
  | true =>
    obtain ⟨x, rfl⟩ := (Equiv.cast (left_carrier D source target true).symm).surjective x
    apply (Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D collapseArrow
      (readTarget collapseArrow D C) true)).injective
    simp only [Equiv.cast_apply, FixedModel.Hom.modelHom_comp, Model.comp_apply]
    erw [comparisonStateHom_apply, ClosedFixedTheory.pullback_map_apply, comparisonStateHom_apply]
    erw [completeMaps_variable collapseArrow D (readSource collapseArrow D C)
        (readTarget collapseArrow D C) (readVariableMaps collapseArrow D C) variableSort,
      completeMaps_variable collapseArrow D (readSource collapseArrow D C)
        (readTarget collapseArrow D C) (readVariableMaps collapseArrow D C) variableSort]
    rw [targetIdentity_apply]
    exact projection_flip_square x

/-- The actual comma morphism is formed from the original independent endpoint maps and their proved square. -/
def independentPair : (comparisonFunctor collapseArrow D).obj C ⟶
    (comparisonFunctor collapseArrow D).obj C :=
  ⟨sourceFlip, targetIdentity, pair_square⟩

/-- Theorem 7.6 constructs the actual mixed FixedHom from the independent endpoint pair. -/
def assembledComparison : FixedModel.Hom C C :=
  assembleCommaHom collapseArrow D independentPair

/-- Original source readout: every variable Bool pair is sent to its second-coordinate flip. -/
theorem assembled_source_variable (x : Bool × Bool) :
    cast (left_carrier D source target true)
      (assembledComparison.modelHom.hom.onSort (leftSort sourceTheory targetTheory true)
        (cast (left_carrier D source target true).symm x)) = (x.1, !x.2) := by
  rw [assembledComparison, assembleCommaHom_apply]
  erw [mixedPairOnSort_left]
  exact sourceFlip_apply true x

/-- Original source readout: every value at the original fixed source sort is unchanged. -/
theorem assembled_source_fixed (x : Bool) :
    cast (left_carrier D source target false)
      (assembledComparison.modelHom.hom.onSort (leftSort sourceTheory targetTheory false)
        (cast (left_carrier D source target false).symm x)) = x := by
  rw [assembledComparison, assembleCommaHom_apply]
  erw [mixedPairOnSort_left]
  exact sourceFlip_apply false x

/-- Original target readout: every original Bool target value is unchanged. -/
theorem assembled_target (s : Unit) (x : target.model.obj.carrier s) :
    cast (right_carrier D source target s)
      (assembledComparison.modelHom.hom.onSort (rightSort sourceTheory targetTheory s)
        (cast (right_carrier D source target s).symm x)) = x := by
  rw [assembledComparison, assembleCommaHom_apply]
  erw [mixedPairOnSort_right, targetIdentity_apply]
  simp only [cast_cast, cast_eq]

/-- Shared-carrier readout: every shared fixed value is unchanged. -/
theorem assembled_shared (k : Unit) (x : C.model.obj.carrier (sharedSort sourceTheory targetTheory k)) :
    assembledComparison.modelHom.hom.onSort (sharedSort sourceTheory targetTheory k) x = x := by
  rw [assembledComparison, assembleCommaHom_apply, mixedPairOnSort_shared]
  simp only [cast_eq]

/-- Whole-source API: reading assembly returns the entire independently supplied source FixedHom. -/
theorem source_map_readback : readSourceMap collapseArrow D assembledComparison = sourceFlip :=
  readSourceMap_assembleCommaHom collapseArrow D independentPair

/-- Whole-target API: reading assembly returns the entire independently supplied target FixedHom. -/
theorem target_map_readback : readTargetMap collapseArrow D assembledComparison = targetIdentity :=
  readTargetMap_assembleCommaHom collapseArrow D independentPair

/-- Whole-pair API: the actual comparison functor recovers the original comma morphism unchanged. -/
theorem whole_pair_readback : (comparisonFunctor collapseArrow D).map assembledComparison = independentPair :=
  comparisonFunctor_map_assembleCommaHom collapseArrow D independentPair

/-- The assembled source comparison genuinely changes the original point (false, false). -/
theorem assembled_source_nontrivial :
    cast (left_carrier D source target true)
      (assembledComparison.modelHom.hom.onSort (leftSort sourceTheory targetTheory true)
        (cast (left_carrier D source target true).symm (false, false))) = (false, true) :=
  assembled_source_variable (false, false)

/-- The retained original H remains noninjective even though this nontrivial endpoint comparison exists. -/
theorem projection_not_injective :
    ¬ Function.Injective (readVariableMaps collapseArrow D C variableSort) :=
  LiteralMixedFixedTargetReadbackExamples.projection_not_injective

end SHIGURE.SemanticChanges.LiteralMixedFixedTargetComparisonExamples
