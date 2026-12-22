import Formal.SHIGURE.Part7.LocalReconstruction.GeometryActionCells
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedExamples

/-! # Testing individual action cells in Example 22.2b

## Implementation notes

The signed projection has two parallel arrows, both acting by identity.
Testing every triple of functions on its fibers also covers functions that
neither arrow supplies. The first two changes affect one value at one input.

A single context cannot distinguish reversed names or detect answers at an
unused name. Copying the same fibers to two contexts makes both errors
well typed, so the name and variance tests can detect them independently
of the carrier values.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.ActionCellTests

/-- The realization component of the signed projection fixes every triple,
with either choice of diagram conditions in Example 22.2b. -/
theorem signed_cells_valid (diagrams : Bool) (g : FiberArrow realizationTypes () ()) :
    (ActionCells.read g).Valid (signedProjection .explicit diagrams).val.realization g :=
  (ActionCells.valid_iff _ _ _).2 rfl

/-- A constant support and a flipped axis give a concrete valid block and
triple beyond both designated actions of the signed example. -/
theorem undesignated_support_fits (diagrams : Bool) :
    let g : FiberArrow realizationTypes () () := ⟨fun _ => true, Bool.not, id⟩
    let p := (signedProjection .explicit diagrams).val.realization
    (∀ e : Bool, g ≠ FiberArrow.ofEdge realization (i := ()) (j := ()) e) ∧
    ActionBlock.Fits (ActionCells.read g).support (p.support ()) (p.support ()) g.support ∧
    (ActionCells.read g).Valid p g := by
  intro g p
  have h := signed_cells_valid diagrams g
  exact ⟨fun _ he => Bool.false_ne_true (congrArg (fun t => t.support false) he).symm,
    h.support, h⟩

/-- Adding just the other Boolean answer at one support input violates
the forward implication of the value test for any signed triple. -/
theorem extra_support_invalid (diagrams : Bool) (g : FiberArrow realizationTypes () ())
    (x : Bool) :
    ¬ ActionCells.Valid
      { ActionCells.read g with support := fun i j y z =>
          (ActionCells.read g).support i j y z ∨ (y = x ∧ z = !(g.support x)) }
      (signedProjection .explicit diagrams).val.realization g := by
  intro h
  have he : g.support x = !(g.support x) :=
    (h.support.value x (!(g.support x))).1 (Or.inr ⟨rfl, rfl⟩)
  exact (show ∀ b : Bool, b ≠ !b by decide) _ he

/-- Removing the unique positive answer at one axis input violates the
reverse implication of the value test, even with all other cells intact. -/
theorem missing_axis_invalid (diagrams : Bool) (g : FiberArrow realizationTypes () ())
    (x : Bool) :
    ¬ ActionCells.Valid
      { ActionCells.read g with axis := fun i j y z =>
          (ActionCells.read g).axis i j y z ∧ (y, z) ≠ (x, g.axis x) }
      (signedProjection .explicit diagrams).val.realization g :=
  fun h => ((h.axis.value x (g.axis x)).2 rfl).2 rfl

/-- The three fibers of the signed example at each of two distinct names. -/
abbrev twoContexts : RealTypes Bool :=
  ⟨fun _ => realizationTypes.Support (), fun _ => realizationTypes.Axis (),
    fun _ => realizationTypes.Observable ()⟩

/-- The original context maps to false, leaving true outside its image. -/
def includeFalse : RealMap .explicit (fun _ : Unit => false) realizationTypes twoContexts :=
  ⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _, fun _ => Equiv.refl _⟩

/-- Duplicate a correct support answer at the unused input name. The other
name and both point values are identical to those of the original answer. -/
def extraName (g : FiberArrow realizationTypes () ()) (x : Bool) : ActionCells twoContexts :=
  let b := ActionCells.read (includeFalse.transport g)
  { b with support := fun i j y z =>
      b.support i j y z ∨ (i = true ∧ j = false ∧ y = x ∧ z = g.support x) }

/-- The copy at true passes every value test at the image pair. The name
test alone excludes both the altered block and the resulting triple. -/
theorem extra_name_invalid (g : FiberArrow realizationTypes () ()) (x : Bool) :
    (ActionCells.read (includeFalse.transport g)).Valid includeFalse g ∧
    (∀ y z, (extraName g x).support false false y z ↔ g.support y = z) ∧
    ¬ ActionBlock.Fits (extraName g x).support (includeFalse.support ())
      (includeFalse.support ()) g.support ∧
    ¬ (extraName g x).Valid includeFalse g := by
  have h := (ActionCells.valid_iff _ includeFalse g).2 rfl
  have bad : ¬ ActionBlock.Fits (extraName g x).support (includeFalse.support ())
      (includeFalse.support ()) g.support :=
    fun t => Bool.false_ne_true
      (t.names true false x (g.support x) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)).1
  refine ⟨h, ?_, bad, fun t => bad t.support⟩
  intro y z
  exact ⟨fun p => p.elim (h.support.value y z).1
    (fun q => False.elim (Bool.false_ne_true q.1)),
    fun p => Or.inl ((h.support.value y z).2 p)⟩

/-- For a triple from false to true the observable graph runs from true
to false. Reversing that graph still gives a Boolean bijection but fails
the test with the original ordered pair of contexts. -/
theorem reversed_observable_invalid :
    let g : FiberArrow twoContexts false true := ⟨id, id, Bool.not⟩
    let p := RealMap.identity .explicit twoContexts
    let b := ActionCells.read g
    let reversed : ActionCells twoContexts :=
      { b with observable := fun i j y z => b.observable j i z y }
    b.Valid p g ∧
    ActionBlock.Fits b.observable (p.observable true) (p.observable false) g.observable ∧
    b.observable true false false true ∧
    ¬ reversed.Valid p g := by
  intro g p b reversed
  have h : b.Valid p g := (ActionCells.valid_iff _ _ _).2 rfl
  have bit : b.observable true false false true := (h.observable.value false true).2 rfl
  exact ⟨h, h.observable, bit,
    fun t => Bool.false_ne_true (t.observable.names false true true false bit).1.symm⟩

end SHIGURE.Reconstruction.Geometry.Examples.ActionCellTests
