import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionRestrictions
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionTables
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedCategory

/-! # All actual actions in the signed comparison (Example 22.2b)

## Implementation notes

A signed arrow in the explicit mode has enough data to act on all three
function spaces, including actions which are not designated context
arrows. We keep the extended format available alongside the smaller
format. Both formats recover the same morphism, even on the nose.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedRecord

open CategoryTheory

variable {glue diagrams : Bool} {L : Type u}
  {X Y Z : SignedRecord.{u,v} .explicit glue diagrams L}
  {i j : X.record.basic.names.Ctx}

/-- Conjugation by the very components stored in a signed arrow. -/
def action (f : X ⟶ Y) (g : FiberArrow X.record.basic.names.real i j) :
    FiberArrow Y.record.basic.names.real (f.val.context.arrows.obj i)
      (f.val.context.arrows.obj j) :=
  f.val.realization.transport g

/-- On every designated arrow the action agrees with the chosen context functor. -/
theorem action_designated (f : X ⟶ Y) (g : X.record.basic.names.Arrow i j) :
    action f (.ofEdge X.record.basic.data.realization g) =
      .ofEdge Y.record.basic.data.realization (f.val.context.arrows.map g) :=
  f.property.realization.transport_edge g

/-- Every actual restriction is transported, and an invalid triple cannot
become a restriction. This uses the same Atom and realization bijections. -/
theorem action_restriction (f : X ⟶ Y) (g : FiberArrow X.record.basic.names.real i j) :
    (action f g).Restriction Y.record.basic.data.realization Y.record.basic.data.base.member ↔
      g.Restriction X.record.basic.data.realization X.record.basic.data.base.member :=
  f.property.readings.transport_restriction_iff f.property.realization
    X.record.basic.valid.realization Y.record.basic.valid.realization g

/-- The identity arrow acts trivially, including on triples outside the category. -/
theorem action_id (g : FiberArrow X.record.basic.names.real i j) :
    action (𝟙 X) g = g :=
  RealMap.identity_transport g

/-- The composite comparison acts by the two successive conjugations. -/
theorem action_comp (f : X ⟶ Y) (h : Y ⟶ Z) (g : FiberArrow X.record.basic.names.real i j) :
    action (f ≫ h) g = action h (action f g) :=
  RealMap.comp_transport f.val.realization h.val.realization g

/-- Signed comparisons with independent tables for all actual action queries. -/
def actions (X Y : SignedRecord.{u,v} .explicit glue diagrams L) : Rows (X ⟶ Y) :=
  RealMap.withActions (comparisons X Y) (fun f => f.val.context.arrows.obj)
    (fun f => f.val.realization)

/-- The extended format changes no principal graph. -/
theorem actions_assemble (t : (actions X Y).Data) :
    (actions X Y).assemble t = (comparisons X Y).assemble t.1 := rfl

/-- A comparison supplied without the action cells has exactly one valid completion. -/
theorem actions_unique (t : (comparisons X Y).Data) :
    ∃! b : (actions X Y).Data, b.1 = t :=
  RealMap.extension_unique (comparisons X Y) (fun f => f.val.context.arrows.obj)
    (fun f => f.val.realization) t

/-- Recover all actual-action slots from the extra finite tables. -/
theorem action_slots (t : (actions X Y).Data) (g : FiberArrow X.record.basic.names.real i j) :
    (ActionCells.rows Y.record.basic.names.real).assemble (t.2 i j g).val =
      ActionCells.read (action ((actions X Y).assemble t) g) :=
  RealMap.table_value (a := ((comparisons X Y).assemble t.1).val.realization) t.2 i j g

/-- For a composite, the action entries are exactly the entries of the second
comparison at the triple obtained using the first comparison. This includes
both the active and inactive names and the reverse observable direction. -/
theorem action_slots_comp (t : (actions X Y).Data) (s : (actions Y Z).Data)
    (g : FiberArrow X.record.basic.names.real i j) :
    let f := (actions X Y).assemble t
    let h := (actions Y Z).assemble s
    let r := (actions X Z).assemble.symm (f ≫ h)
    (ActionCells.rows Z.record.basic.names.real).assemble (r.2 i j g).val =
      (ActionCells.rows Z.record.basic.names.real).assemble
        (s.2 _ _ (action f g)).val := by
  dsimp only
  rw [action_slots, action_slots, Equiv.apply_symm_apply, action_comp]

end SHIGURE.Reconstruction.Geometry.SignedRecord
