import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionCells

/-! # Adding independently tested action tables (Example 22.2b)

## Implementation notes

The three blocks for every input are finite-table data in their own
right. We check them against the same carrier graphs used by the original
comparison. The test leaves exactly one set of answers. Thus even when
these blocks are required in the input the principal morphisms and their
equality are unchanged.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Geometry.RealMap

variable {C D : Type u} {U : RealTypes C} {V : RealTypes D} {f : C → D}

/-- All the checked blocks for one explicit comparison, including triples
which fail the reading test. -/
def actionTables (a : RealMap .explicit f U V) :
    Rows (∀ i j, ∀ g : FiberArrow U i j, {b : ActionCells V // b.Valid a g}) :=
  Rows.family fun _ => Rows.family fun _ => Rows.family fun g =>
    (ActionCells.rows V).check (fun b => b.Valid a g)

/-- Reconstruct the values of the unique valid blocks from the comparison. -/
def answers (a : RealMap .explicit f U V) (i j : C) (g : FiberArrow U i j) :
    {b : ActionCells V // b.Valid a g} :=
  ⟨ActionCells.read (a.transport g), (ActionCells.valid_iff _ _ _).2 rfl⟩

/-- All the independently checked answers must agree, including negative entries. -/
theorem answers_unique (a : RealMap .explicit f U V)
    (b : ∀ i j, ∀ g : FiberArrow U i j, {c : ActionCells V // c.Valid a g}) :
    b = a.answers := by
  funext i j g
  exact Subtype.ext ((ActionCells.valid_iff _ _ _).1 (b i j g).property)

/-- The actual values recovered from a candidate action table. -/
theorem table_value {a : RealMap .explicit f U V} (t : a.actionTables.Data)
    (i j : C) (g : FiberArrow U i j) :
    (ActionCells.rows V).assemble (t i j g).val = ActionCells.read (a.transport g) :=
  (ActionCells.valid_iff _ _ _).1 (t i j g).property

/-- The support entry is a bit of the input table, also on pairs with wrong names. -/
theorem table_support {a : RealMap .explicit f U V} (t : a.actionTables.Data)
    (i j : C) (g : FiberArrow U i j) (k l : D) (y : V.Support k) (z : V.Support l) :
    ((t i j g).val.1 k l).value (y, z) ↔
      ActionBlock.graph (a.transport g).support k l y z := by
  change ((ActionCells.rows V).assemble (t i j g).val).support k l y z ↔ _
  rw [table_value]
  rfl

/-- All axis entries can be read without an inverse on the context names. -/
theorem table_axis {a : RealMap .explicit f U V} (t : a.actionTables.Data)
    (i j : C) (g : FiberArrow U i j) (k l : D) (y : V.Axis k) (z : V.Axis l) :
    ((t i j g).val.2.1 k l).value (y, z) ↔
      ActionBlock.graph (a.transport g).axis k l y z := by
  change ((ActionCells.rows V).assemble (t i j g).val).axis k l y z ↔ _
  rw [table_value]
  rfl

/-- To query a restriction from the second name to the first we reverse the two indices. -/
theorem table_observable {a : RealMap .explicit f U V} (t : a.actionTables.Data)
    (i j : C) (g : FiberArrow U i j) (k l : D) (y : V.Observable l) (z : V.Observable k) :
    ((t i j g).val.2.2 l k).value (y, z) ↔
      ActionBlock.graph (a.transport g).observable l k y z := by
  change ((ActionCells.rows V).assemble (t i j g).val).observable l k y z ↔ _
  rw [table_value]
  rfl

/-- At a true inverse support entry the action bit is exactly the forward
slot for the original support map. -/
theorem support_graph (d : (rows .explicit f U V).Data)
    (t : ((rows .explicit f U V).assemble d).actionTables.Data)
    {i j : C} (g : FiberArrow U i j) (x : U.Support i) (y : V.Support (f i))
    (z : V.Support (f j)) (h : (d.1 i).val.2.graph () y x) :
    ((t i j g).val.1 (f i) (f j)).value (y, z) ↔ (d.1 j).val.1.graph () (g.support x) z := by
  rw [table_support, ActionBlock.graph_iff, ← (Mode.inverse_value (d.1 i) x y).mp h]
  exact (Rows.bijection_forward (d.1 j) _ _).symm

/-- The inverse and forward axis slots compute the entire axis action. -/
theorem axis_graph (d : (rows .explicit f U V).Data)
    (t : ((rows .explicit f U V).assemble d).actionTables.Data)
    {i j : C} (g : FiberArrow U i j) (x : U.Axis i) (y : V.Axis (f i))
    (z : V.Axis (f j)) (h : (d.2.1 i).val.2.graph () y x) :
    ((t i j g).val.2.1 (f i) (f j)).value (y, z) ↔
      (d.2.1 j).val.1.graph () (g.axis x) z := by
  rw [table_axis, ActionBlock.graph_iff, ← (Mode.inverse_value (d.2.1 i) x y).mp h]
  exact (Rows.bijection_forward (d.2.1 j) _ _).symm

/-- For an observable, the inverse entry occurs at the target and the forward
entry at the source of the original triple. -/
theorem observable_graph (d : (rows .explicit f U V).Data)
    (t : ((rows .explicit f U V).assemble d).actionTables.Data)
    {i j : C} (g : FiberArrow U i j) (x : U.Observable j) (y : V.Observable (f j))
    (z : V.Observable (f i)) (h : (d.2.2 j).val.2.graph () y x) :
    ((t i j g).val.2.2 (f j) (f i)).value (y, z) ↔
      (d.2.2 i).val.1.graph () (g.observable x) z := by
  rw [table_observable, ActionBlock.graph_iff, ← (Mode.inverse_value (d.2.2 j) x y).mp h]
  exact (Rows.bijection_forward (d.2.2 i) _ _).symm

variable {M : Type v} (p : Rows.{v,w} M) (names : M → C → D)
  (a : ∀ x, RealMap .explicit (names x) U V)

/-- Add all actual-action entries to any format retaining the three carrier bijections. -/
def withActions : Rows.{v,max w u} M :=
  (p.next (fun x => (a x).actionTables)).pack
    { toFun := Sigma.fst
      invFun := fun x => ⟨x, (a x).answers⟩
      left_inv := by
        rintro ⟨x, b⟩
        exact congrArg (Sigma.mk x) ((a x).answers_unique b).symm
      right_inv := fun _ => rfl }

/-- Assembly of the extended table uses the same principal graphs. -/
theorem withActions_assemble (t : (withActions p names a).Data) :
    (withActions p names a).assemble t = p.assemble t.1 := rfl

/-- A principal table has precisely one admissible extension to all action entries. -/
theorem extension_unique (t : p.Data) :
    ∃! b : (withActions p names a).Data, b.1 = t := by
  refine ⟨⟨t, (a (p.assemble t)).actionTables.assemble.symm (a (p.assemble t)).answers⟩,
    rfl, fun b hb => ?_⟩
  apply (withActions p names a).assemble.injective
  exact congrArg p.assemble hb

end SHIGURE.Reconstruction.Geometry.RealMap
