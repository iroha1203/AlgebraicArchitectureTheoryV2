import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedQueries

/-! # Signed queries on the action tables of Example 22.2b

## Implementation notes

Each forward point carries its context. Injectivity of the point constructor
therefore recovers both names before comparing values in their fibers.
Only the input fiber needs an inverse. Keeping the candidate names arbitrary
also tests inactive cells, which a proof restricted to the two image names
would miss. The table results use the original slots supplied to assembly.
-/

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

/-- Common graph calculation for the three realization queries in Example 22.2b.
The point constructor supplies injectivity and transport supplies the commuting square. -/
private theorem points_iff_graph {C P : Type u} {T : Type v} {V : C → Type u} {i j : C}
    (point : ∀ k, V k → T)
    (inj : ∀ {a b} {x : V a} {y : V b}, point a x = point b y → a = b ∧ HEq x y)
    (e : P ≃ V i) (h : V i → V j) {s : P → V j} (comm : ∀ x, h (e x) = s x)
    (k l : C) (y : V k) (z : V l) :
    (∃ x, point i (e x) = point k y ∧ point j (s x) = point l z) ↔
      ActionBlock.graph h k l y z := by
  constructor
  · rintro ⟨x, hy, hz⟩
    obtain ⟨rfl, ey⟩ := inj hy
    obtain ⟨rfl, ez⟩ := inj hz
    rw [ActionBlock.graph_iff, ← eq_of_heq ey, comm]
    exact eq_of_heq ez
  · intro p
    obtain ⟨rfl, rfl⟩ := ActionBlock.names p
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, rfl, congrArg (point j) ((comm x).symm.trans ((ActionBlock.graph_iff h _ _).mp p))⟩

variable {L : Type u} {glue diagrams : Bool}
  {X Y : SignedRecord.{u,v} .explicit glue diagrams L}
  (f : X ⟶ Y) (t : (SignedRecord.actions X Y).Data)
  {i j : X.record.basic.names.Ctx} (g : FiberArrow X.record.basic.names.real i j)
  (k l : Y.record.basic.names.Ctx)

/-- The support query reads the action of any triple in Example 22.2b using the
support bijections of the explicit comparison. -/
theorem support_iff_action (y : Y.record.basic.names.real.Support k)
    (z : Y.record.basic.names.real.Support l) :
    answer f (.support i j g k l y z) ↔
      (ActionCells.read (SignedRecord.action f g)).support k l y z := by
  rw [support_iff]
  exact points_iff_graph (Forward.support (D := Y.record.basic.names))
    (fun p => Forward.support.inj p) (f.val.realization.support i)
    (SignedRecord.action f g).support (f.val.realization.transport_support g) k l y z

/-- The axis query uses the realized axes of Example 22.2b at both endpoints,
including candidate names outside the image of the context functor. -/
theorem axis_iff_action (y : Y.record.basic.names.real.Axis k)
    (z : Y.record.basic.names.real.Axis l) :
    answer f (.axis i j g k l y z) ↔
      (ActionCells.read (SignedRecord.action f g)).axis k l y z := by
  rw [axis_iff]
  exact points_iff_graph (Forward.axis (D := Y.record.basic.names))
    (fun p => Forward.axis.inj p) (f.val.realization.axis i)
    (SignedRecord.action f g).axis (f.val.realization.transport_axis g) k l y z

/-- The observable action of Example 22.2b starts at the second context.
Its query uses the input bijection there even for a triple outside the category. -/
theorem observable_iff_action (y : Y.record.basic.names.real.Observable k)
    (z : Y.record.basic.names.real.Observable l) :
    answer f (.observable i j g k l y z) ↔
      (ActionCells.read (SignedRecord.action f g)).observable k l y z := by
  rw [observable_iff]
  exact points_iff_graph (Forward.realized (D := Y.record.basic.names))
    (fun p => Forward.realized.inj p) (f.val.realization.observable j)
    (SignedRecord.action f g).observable (f.val.realization.transport_observable g) k l y z

/-- Assembly in Example 22.2b preserves each support bit of the supplied action tables. -/
theorem support_assemble_iff (y : Y.record.basic.names.real.Support k)
    (z : Y.record.basic.names.real.Support l) :
    answer ((SignedRecord.actions X Y).assemble t) (.support i j g k l y z) ↔
      ((t.2 i j g).val.1 k l).value (y, z) := by
  rw [support_iff_action, ← SignedRecord.action_slots t g]
  rfl

/-- Assembly in Example 22.2b preserves the independent axis block at every pair of names. -/
theorem axis_assemble_iff (y : Y.record.basic.names.real.Axis k)
    (z : Y.record.basic.names.real.Axis l) :
    answer ((SignedRecord.actions X Y).assemble t) (.axis i j g k l y z) ↔
      ((t.2 i j g).val.2.1 k l).value (y, z) := by
  rw [axis_iff_action, ← SignedRecord.action_slots t g]
  rfl

/-- Assembly in Example 22.2b recovers the observable slot in the input and output
order of the restriction, including inactive entries of the supplied table. -/
theorem observable_assemble_iff (y : Y.record.basic.names.real.Observable k)
    (z : Y.record.basic.names.real.Observable l) :
    answer ((SignedRecord.actions X Y).assemble t) (.observable i j g k l y z) ↔
      ((t.2 i j g).val.2.2 k l).value (y, z) := by
  rw [observable_iff_action, ← SignedRecord.action_slots t g]
  rfl

end SHIGURE.Reconstruction.Geometry.SignedQuery
