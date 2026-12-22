import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionExamples
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryClassRecovery

/-! # Distinguishing action entries after quotienting (Example 22.2b)

## Implementation notes

Two signed comparisons may agree on all designated actions and still
differ on another triple. Query one support cell of that triple in the
actual finite tables. The auxiliary invariant identifications cannot
erase this difference.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- Querying the action rows of a given comparison recovers the full
action graph at the indicated input, including every inactive pair. -/
theorem SignedRecord.read_action {glue diagrams : Bool} {L : Type u}
    {X Y : SignedRecord.{u,v} .explicit glue diagrams L} (f : X ⟶ Y)
    {i j : X.record.basic.names.Ctx} (g : FiberArrow X.record.basic.names.real i j) :
    (ActionCells.rows Y.record.basic.names.real).assemble
      (((actions X Y).assemble.symm f).2 i j g).val = ActionCells.read (action f g) := by
  rw [action_slots, Equiv.apply_symm_apply]

namespace Examples.FiberActions

/-- Compare the two supports at the same input and output, using the rows
which are tested by the full signed presentation. -/
def cell {d : Bool}
    (f : signedRecord .explicit d (ℤ × ℤ) ⟶ signedRecord .explicit d ℤ) : Prop :=
  let t := (SignedRecord.actions _ _).assemble.symm f
  ((t.2 () () (constant false)).val.1 () ()).value (false, false)

/-- This particular query can be computed without selecting a representative
of the coefficient ring quotient. -/
theorem cell_iff {d : Bool}
    (f : signedRecord .explicit d (ℤ × ℤ) ⟶ signedRecord .explicit d ℤ) :
    cell f ↔ (SignedRecord.action f (constant false)).support false = false := by
  change ((ActionCells.rows _).assemble
    (((SignedRecord.actions _ _).assemble.symm f).2 () () (constant false)).val).support
      () () false false ↔ _
  rw [SignedRecord.read_action]
  exact ActionBlock.graph_iff (X := realizationTypes.Support) (i := ()) (j := ())
    (SignedRecord.action f (constant false)).support false false

/-- A single positive and a single negative answer separate the two actions. -/
theorem cells_differ (d : Bool) :
    cell (signedProjection .explicit d) ∧ ¬ cell (flippedProjection d) :=
  ⟨(cell_iff _).2 rfl, fun h => Bool.false_ne_true ((cell_iff _).1 h).symm⟩

/-- The projected invariant still has several choices, but no such choice
identifies the two distinct principal maps at the local level. -/
theorem classes_differ (d : Bool) :
    let Q := SignedRecord.choices.{0,0} .explicit true d Unit
    let P := SignedRecord.actionPresentation.{0,0} true d Unit
    Q.classEquiv P _ _ (signedProjection .explicit d) ≠
      Q.classEquiv P _ _ (flippedProjection d) := by
  intro Q P h
  have k := (Q.classEquiv P _ _).injective h
  exact (cells_differ d).2 ((congrArg cell k).mp (cells_differ d).1)

end Examples.FiberActions

end SHIGURE.Reconstruction.Geometry
