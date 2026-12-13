import Formal.SHIGURE.Part3.SemanticChanges.NativeSetLiteralTotalRecovery
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedTargetComparisonExamples

/-! # Actual fixed Set comparison with a nonempty shared Bool carrier

The original independent source flip and target identity preserve the
noninjective projection into the fixed target. Reading the actual total
comparison recovers both whole arrows, the original source flip and the
identity on the single original shared carrier.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetLiteralTotalFixedExamples

open CategoryTheory LiteralMixed LiteralMixedFixedTargetExamples
open LiteralMixedFixedTargetComparisonExamples NativeSetTotalConsumers

/-- The shared Bool structure in Construction 7.5 makes the fixed-carrier condition testable on two
points. -/
private abbrev data := ClosedFixedTheoryEmptyExamples.boolStructure
/-- Use the fixed model of the collapse in Theorem 7.6 to test recovery of a comparison with a
nonidentity source. -/
private abbrev fixture := LiteralMixedFixedTargetReadbackExamples.fixedModel

/-- Transport the involution along a carrier equality to verify the source flip in the example for
Theorem 7.6. -/
private theorem conjugate_involutive {X Y : Type u} (same : X = Y) (g : Y → Y)
    (twice : Function.Involutive g) :
    Function.Involutive (fun x => cast same.symm (g (cast same x))) := by
  subst Y
  exact twice

/-- The coordinate flip supplies its own inverse on the source of the Bool comparison in Theorem
7.6. -/
private theorem sourceFlip_twice : sourceFlip ≫ sourceFlip = 𝟙 (readSource collapseArrow data fixture) := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  change sourceFlip.modelHom.hom.onSort s (sourceFlip.modelHom.hom.onSort s x) = x
  cases s
  · exact conjugate_involutive
      (left_carrier data LiteralMixedFixedTargetExamples.source LiteralMixedFixedTargetExamples.target false)
      id (fun _ => rfl) x
  · exact conjugate_involutive
      (left_carrier data LiteralMixedFixedTargetExamples.source LiteralMixedFixedTargetExamples.target true)
      (fun y => (y.1, !y.2)) (fun ⟨_, _⟩ => by simp only [Bool.not_not]) x

/-- The target of the Bool collapse stays fixed, so its identity supplies the inverse target
component for Theorem 7.6. -/
private theorem targetIdentity_twice :
    targetIdentity ≫ targetIdentity = 𝟙 (readTarget collapseArrow data fixture) := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  rfl

/-- The two endpoint involutions determine the inverse mixed comparison by extensionality in the
Theorem 7.6 example. -/
private theorem assembledComparison_twice :
    assembledComparison ≫ assembledComparison = 𝟙 fixture := by
  apply mixedMap_ext collapseArrow data
  · rw [readSourceMap_comp, source_map_readback, readSourceMap_id]
    exact sourceFlip_twice
  · rw [readTargetMap_comp, target_map_readback, readTargetMap_id]
    exact targetIdentity_twice

/-- The original fixed-target comparison is an actual mixed isomorphism. -/
def fixedTargetComparisonIso : fixture ≅ fixture :=
  ⟨assembledComparison, assembledComparison, assembledComparison_twice, assembledComparison_twice⟩

/-- Evaluate the original nonidentity comparison in the actual Set total category. -/
def fixedTargetTotalComparison :
    (literalTotal collapseArrow data fixture).toCore ⟶ (literalTotal collapseArrow data fixture).toCore :=
  literalTotalComparison collapseArrow data fixedTargetComparisonIso

/-- The actual comparison preserves the original shared Bool and its two theory identities. -/
theorem fixedTargetTotalComparison_isFixed :
    IsLiteralFixedComparison collapseArrow data fixedTargetTotalComparison :=
  literalTotalComparison_isFixed collapseArrow data fixedTargetComparisonIso

/-- The whole independently constructed comparison, including its inverse, is recovered from the actual total Hom. -/
theorem fixedTargetTotalComparison_recovered :
    literalComparisonOfTotal collapseArrow data fixedTargetTotalComparison_isFixed =
      fixedTargetComparisonIso :=
  literalComparisonOfTotal_toTotal collapseArrow data fixedTargetComparisonIso

/-- The actual total comparison decodes to the prescribed identity on the nonempty original shared sort. -/
theorem fixedTargetTotalComparison_shared (k : Unit)
    (x : fixture.model.obj.carrier (sharedSort sourceTheory targetTheory k)) :
    (FixedModel.Hom.modelHom
      (literalComparisonOfTotal collapseArrow data fixedTargetTotalComparison_isFixed).hom).hom.onSort
        (sharedSort sourceTheory targetTheory k) x = x := by
  simpa only [cast_eq] using
    literalComparisonOfTotal_shared collapseArrow data fixedTargetTotalComparison_isFixed k x

/-- The recovered comparison actually flips the second variable coordinate, leaving the first projection available. -/
theorem fixedTargetTotalComparison_nonidentity :
    cast (left_carrier data LiteralMixedFixedTargetExamples.source LiteralMixedFixedTargetExamples.target true)
      ((FixedModel.Hom.modelHom
        (literalComparisonOfTotal collapseArrow data fixedTargetTotalComparison_isFixed).hom).hom.onSort
          (leftSort sourceTheory targetTheory true)
          (cast (left_carrier data LiteralMixedFixedTargetExamples.source
            LiteralMixedFixedTargetExamples.target true).symm (false, false))) = (false, true) := by
  rw [fixedTargetTotalComparison_recovered]
  exact assembled_source_nontrivial

end SHIGURE.SemanticChanges.NativeSetLiteralTotalFixedExamples
