import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerveChains
import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryCompositionReadout
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedTargetHomExamples

/-! # Composable noninvertible changes with an actual fixed sort

The first state forgets the second Boolean coordinate. The next theory
maps the variable sort into the common fixed sort, where the second
state takes the first Boolean coordinate. The actual two-edge nerve
retains both noninvertible arrows and computes their long composite.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheoryNerveExample

open CategoryTheory LiteralMixed LiteralMixedFixedTargetExamples NativeSetFixedTheory

private abbrev D := ClosedFixedTheoryEmptyExamples.boolStructure
private abbrev I := 𝟭 (ClosedFixedTheory NameOnlyFullExamples.emptyCarrierSignature)
private abbrev C := TotalCategory (semantics I D)
private abbrev sourceModel := LiteralMixedFixedTargetExamples.source
private abbrev targetModel := LiteralMixedFixedTargetExamples.target
private abbrev X : C := ⟨sourceTheory, sourceModel⟩
private abbrev Y : C := ⟨targetTheory, targetModel⟩

private def trim : (s : Bool) → sourceCarrier s → sourceCarrier s
  | false => id
  | true => fun x => (x.1, false)

private def trimMaps : VariableMaps (𝟙 sourceTheory) D sourceModel sourceModel :=
  fun s => trim s.val

private theorem trimPreserves : PrimitivePreserves (representative (𝟙 sourceTheory)) sourceModel.model
    sourceModel.model (completeH (𝟙 sourceTheory) D sourceModel sourceModel trimMaps) where
  total n := PEmpty.elim n
  relation r := PEmpty.elim r
  partialDomain p := PEmpty.elim p
  partialValue p := PEmpty.elim p
  quantity q := PEmpty.elim q

/-- The original first lawful family acts on the actual fixed model. -/
def trimEdge : X ⟶ X :=
  (arrow I D ⟨sourceTheory, sourceTheory, 𝟙 sourceTheory, sourceModel, sourceModel, ⟨trimMaps, trimPreserves⟩⟩).hom

/-- The second lawful family is the original quotient arrow to the shared fixed sort. -/
def projectionEdge : X ⟶ Y :=
  ⟨collapseArrow, LiteralMixedFixedTargetHomExamples.projectionHom⟩

/-- The first edge retains the first coordinate and resets the second. -/
theorem trim_point (x : Bool × Bool) :
    statePoint I D trimEdge variableSort.val x = (x.1, false) :=
  toFixedHom_variable (𝟙 sourceTheory) D sourceModel sourceModel trimMaps trimPreserves variableSort x

/-- The second edge projects to the retained first coordinate. -/
theorem projection_point (x : Bool × Bool) :
    statePoint I D projectionEdge variableSort.val x = x.1 :=
  LiteralMixedFixedTargetHomExamples.projection_readout x

private theorem notIso_of_noninjective {A B : C} (f : A ⟶ B)
    (s : A.base.theory.signature.SortType) (noninjective : ¬ Function.Injective (statePoint I D f s)) :
    ¬ IsIso f := by
  intro iso
  letI : IsIso f.fiber := ((total_isIso_iff (semantics I D) f).1 iso).2
  let e := asIso f.fiber
  have inverse : Function.LeftInverse
      ((FixedModel.Hom.modelHom e.inv).hom.onSort s)
      ((FixedModel.Hom.modelHom f.fiber).hom.onSort s) := by
    intro x
    have point := congrArg
      (fun t : FixedModel.Hom A.fiber A.fiber => t.modelHom.hom.onSort s x) e.hom_inv_id
    simpa only [FixedModel.Hom.modelHom_comp, Model.comp_apply,
      FixedModel.Hom.modelHom_id, Model.id_apply] using point
  exact noninjective
    ((Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D (I.map f.base) B.fiber s)).injective.comp
      inverse.injective)

/-- The actual first edge of the nerve is noninvertible. -/
theorem trim_not_iso : ¬ IsIso trimEdge := by
  apply notIso_of_noninjective trimEdge variableSort.val
  intro hi
  have equal : statePoint I D trimEdge variableSort.val (false, false) =
      statePoint I D trimEdge variableSort.val (false, true) := by
    rw [trim_point, trim_point]
  exact Bool.false_ne_true (congrArg Prod.snd (hi equal))

/-- The actual theory-changing edge of the nerve is noninvertible. -/
theorem projection_not_iso : ¬ IsIso projectionEdge := by
  apply notIso_of_noninjective projectionEdge variableSort.val
  intro hi
  have equal : statePoint I D projectionEdge variableSort.val (false, false) =
      statePoint I D projectionEdge variableSort.val (false, true) := by
    rw [projection_point, projection_point]
  exact Bool.false_ne_true (congrArg Prod.snd (hi equal))

/-- The two original noninvertible arrows are composable in the actual nerve. -/
def chain : ChangeNerveGroupoid C 2 :=
  ⟨ComposableArrows.mk₂ trimEdge projectionEdge⟩

/-- Taking the nerve long edge computes the original quotient composite on each input. -/
theorem chain_long_point (x : Bool × Bool) :
    statePoint I D (changeNerveEdge chain 0 2 (by decide)) variableSort.val x = x.1 := by
  have h := statePoint_comp I D trimEdge projectionEdge variableSort.val x
  change statePoint I D (trimEdge ≫ projectionEdge) variableSort.val x =
    statePoint I D projectionEdge variableSort.val (statePoint I D trimEdge variableSort.val x) at h
  change statePoint I D (trimEdge ≫ projectionEdge) variableSort.val x = x.1
  rw [h, trim_point, projection_point]

end SHIGURE.SemanticChanges.NativeSetFixedTheoryNerveExample
