import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedTargetReadbackExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedStrictHomFiber

/-! # All actual arrows from the variable source into the fixed target

Theorem 7.6 retains the original first projection Bool × Bool → Bool when
the variable source sort maps into a shared fixed target sort. Primitive
preservation follows from the empty original source primitive families.
The actual quotient-valued arrow remains noninjective, and the strict-fiber
and all-Hom equivalences recover arbitrary original arrows whole.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedFixedTargetHomExamples

open CategoryTheory LiteralMixed LiteralMixedFixedTargetExamples

/-- The independent endpoints share the original prescribed Bool fixed structure. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.boolStructure

/-- Empty original source primitive families generate all existing preservation equations. -/
private theorem canonical_preserves :
    PrimitivePreserves (representative collapseArrow) source.model target.model
      (completeH collapseArrow D source target rawH) := {
  total := fun n => PEmpty.elim n
  relation := fun r => PEmpty.elim r
  partialDomain := fun p => PEmpty.elim p
  partialValue := fun p => PEmpty.elim p
  quantity := fun q => PEmpty.elim q }

/-- The whole original raw first projection is lawful even with its fixed target sort. -/
def lawfulMaps : LawfulVariableMaps collapseArrow D source target := ⟨rawH, canonical_preserves⟩

/-- The original first projection as an actual arrow into the quotient pullback of the independent target. -/
def projectionHom : FixedModel.Hom source ((ClosedFixedTheory.pullback D collapseArrow).obj target) :=
  fixedHomEquiv collapseArrow D source target lawfulMaps

/-- Actual quotient-target readout returns the native first coordinate of every original input. -/
theorem projection_readout (x : Bool × Bool) :
    cast (ClosedFixedTheory.pullbackObj_carrier D collapseArrow target variableSort.val)
      (projectionHom.modelHom.hom.onSort variableSort.val x) = x.1 :=
  toFixedHom_variable collapseArrow D source target rawH canonical_preserves variableSort x

/-- The actual Hom remains noninjective on the original variable source carrier. -/
theorem projection_not_injective :
    ¬ Function.Injective (projectionHom.modelHom.hom.onSort variableSort.val) := by
  intro injective
  have values :
      projectionHom.modelHom.hom.onSort variableSort.val (false, false) =
        projectionHom.modelHom.hom.onSort variableSort.val (false, true) := by
    apply (Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D collapseArrow target variableSort.val)).injective
    simp only [Equiv.cast_apply]
    rw [projection_readout, projection_readout]
  exact Bool.noConfusion (congrArg Prod.snd (injective values))

/-- The whole original canonical comparison model in the strictly fixed endpoint fiber. -/
def projectionFiber : StrictEndpointFiber collapseArrow D source target :=
  ⟨LiteralMixedFixedTargetReadbackExamples.fixedModel,
    LiteralMixedFixedTargetReadbackExamples.source_fixed_model,
    LiteralMixedFixedTargetReadbackExamples.target_fixed_model⟩

/-- The strict-fiber model reads as precisely the original actual first-projection arrow. -/
theorem projectionFiber_hom :
    strictEndpointHomEquiv collapseArrow D source target projectionFiber = projectionHom :=
  strictEndpointHomEquiv_assemble collapseArrow D source target lawfulMaps

/-- Reconstructing the original projection arrow recovers the entire original canonical comparison model. -/
theorem projectionHom_fiber :
    (strictEndpointHomEquiv collapseArrow D source target).symm projectionHom = projectionFiber := by
  rw [← projectionFiber_hom]
  exact strictEndpointHomEquiv_left_inverse collapseArrow D source target projectionFiber

/-- Reading the constructed arrow retains the entire original raw map family into the fixed target. -/
theorem projectionHom_maps : fromFixedHomMaps collapseArrow D source target projectionHom = rawH :=
  fromFixedHomMaps_toFixedHom collapseArrow D source target rawH canonical_preserves

/-- Every arbitrary actual quotient-target arrow is recovered whole by the all-Hom equivalence. -/
theorem arbitrary_hom_roundtrip
    (g : FixedModel.Hom source ((ClosedFixedTheory.pullback D collapseArrow).obj target)) :
    fixedHomEquiv collapseArrow D source target ((fixedHomEquiv collapseArrow D source target).symm g) = g :=
  (fixedHomEquiv collapseArrow D source target).apply_symm_apply g

/-- Every arbitrary actual quotient-target arrow is recovered whole by strict-fiber reconstruction and readback. -/
theorem arbitrary_strict_hom_roundtrip
    (g : FixedModel.Hom source ((ClosedFixedTheory.pullback D collapseArrow).obj target)) :
    strictEndpointHomEquiv collapseArrow D source target
      ((strictEndpointHomEquiv collapseArrow D source target).symm g) = g :=
  strictEndpointHomEquiv_right_inverse collapseArrow D source target g

/-- Every actual comparison model in this strict endpoint fiber is recovered whole. -/
theorem arbitrary_fiber_roundtrip (C : StrictEndpointFiber collapseArrow D source target) :
    (strictEndpointHomEquiv collapseArrow D source target).symm
      (strictEndpointHomEquiv collapseArrow D source target C) = C :=
  strictEndpointHomEquiv_left_inverse collapseArrow D source target C

end SHIGURE.SemanticChanges.LiteralMixedFixedTargetHomExamples
