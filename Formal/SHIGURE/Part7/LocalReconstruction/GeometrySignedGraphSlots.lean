import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedQueries

/-! # Original graph slots for signed point queries (Example 22.2b)

## Implementation notes

Fix an accepted comparison table and use its earlier rows to type the later
graphs. Directed components have just one slot per pair. For bijections use
both entries of the table, which agree after transposing the arguments.
The reverse arrows on contexts are separately supplied directed graphs.
The variable, datum and relation slots indexed by this return functor
are treated in the companion result on raw queries.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

/-- A point tag preserves precisely the graph equality of this slot. -/
private theorem tagged {A B : Type u} {T : Type w} (t : FunctionGraph A B)
    (tag : B → T) (h : Function.Injective tag) (x : A) (y : B) :
    t.graph () x y ↔ tag (FunctionGraph.value t x) = tag y :=
  (FunctionGraph.mem_iff t x y).trans h.eq_iff.symm

/-- Both entries of an inverse pair can be tested by the same tagged equality. -/
private theorem paired {A B : Type u} {T : Type w} (t : (Rows.bijection A B).Data)
    (tag : B → T) (h : Function.Injective tag) (x : A) (y : B) :
    let p := tag ((Rows.bijection A B).assemble t x) = tag y
    (t.val.1.graph () x y ↔ p) ∧ (t.val.2.graph () y x ↔ p) := by
  exact ⟨(Rows.bijection_forward t x y).trans h.eq_iff.symm,
    (Rows.bijection_backward t x y).trans
      (((Rows.bijection A B).assemble t).symm_apply_eq.trans (eq_comm.trans h.eq_iff.symm))⟩

variable {L : Type u} {m : Mode} {glue diagrams : Bool}

section Common

variable {X Y : SignedRecord.{u,v} m glue diagrams L}
  (t : (SignedRecord.comparisons X Y).Data)

/-- The source graph is directed. -/
theorem source_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Source)
      (y : Y.record.basic.names.Source),
    t.val.1.1.1.graph () x y ↔
      answer f (.forward (.source x) (.source y)) := by
  intro f x y
  exact tagged t.val.1.1.1 Forward.source
    (fun _ _ h => Forward.source.inj h) x y

/-- Both Atom graphs test the same ordered pair. -/
theorem atom_slots :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Atom)
      (y : Y.record.basic.names.Atom),
    let p := answer f (.forward (.atom x) (.atom y))
    (t.val.1.1.2.1.val.1.graph () x y ↔ p) ∧
      (t.val.1.1.2.1.val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired t.val.1.1.2.1 Forward.atom
    (fun _ _ h => Forward.atom.inj h) x y

/-- Object names can have the same image. -/
theorem object_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Object)
      (y : Y.record.basic.names.Object),
    t.val.1.1.2.2.1.graph () x y ↔
      answer f (.forward (.object x) (.object y)) := by
  intro f x y
  exact tagged t.val.1.1.2.2.1 Forward.object
    (fun _ _ h => Forward.object.inj h) x y

/-- The operation has two independently queried endpoints. -/
theorem operation_slot (i j : X.record.basic.names.Object) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Op i j)
      (y : Y.record.basic.names.Op (f.val.base.objects.obj i) (f.val.base.objects.obj j)),
    (t.val.1.1.2.2.2 i j).graph () x y ↔
      answer f (.forward (.operation i j x)
        (.operation (f.val.base.objects.obj i) (f.val.base.objects.obj j) y)) := by
  intro f x y
  exact tagged (t.val.1.1.2.2.2 i j)
    (Forward.operation (f.val.base.objects.obj i) (f.val.base.objects.obj j))
    (fun _ _ h => eq_of_heq (Forward.operation.inj h).2.2) x y

/-- The equation graph and its inverse both recover the index pair. -/
theorem law_slots :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Index)
      (y : Y.record.basic.names.law.Index),
    let p := answer f (.forward (.law x) (.law y))
    (t.val.1.2.1.1.val.1.graph () x y ↔ p) ∧
      (t.val.1.2.1.1.val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired t.val.1.2.1.1 Forward.law
    (fun _ _ h => Forward.law.inj h) x y

/-- An input retains its equation index. -/
theorem input_slot (i : X.record.basic.names.law.Index) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Input i)
      (y : Y.record.basic.names.law.Input (f.val.law.index i)),
    t.val.1.2.1.2.1.graph i x y ↔
      answer f (.forward (.input i x) (.input (f.val.law.index i) y)) := by
  intro f x y
  exact (MapTable.graph_iff t.val.1.2.1.2.1 i x y).trans
    (show Function.Injective (Forward.input (D := Y.record.basic.names) (f.val.law.index i))
      from fun _ _ h => eq_of_heq (Forward.input.inj h).2).eq_iff.symm

/-- Each term query includes its equation. -/
theorem term_slot (i : X.record.basic.names.law.Index) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Term i)
      (y : Y.record.basic.names.law.Term (f.val.law.index i)),
    t.val.1.2.1.2.2.1.graph i x y ↔
      answer f (.forward (.term i x) (.term (f.val.law.index i) y)) := by
  intro f x y
  exact (MapTable.graph_iff t.val.1.2.1.2.2.1 i x y).trans
    (show Function.Injective (Forward.term (D := Y.record.basic.names) (f.val.law.index i))
      from fun _ _ h => eq_of_heq (Forward.term.inj h).2).eq_iff.symm

/-- The result of evaluation has its own graph. -/
theorem result_slot (i : X.record.basic.names.law.Index) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Result i)
      (y : Y.record.basic.names.law.Result (f.val.law.index i)),
    t.val.1.2.1.2.2.2.1.graph i x y ↔
      answer f (.forward (.result i x) (.result (f.val.law.index i) y)) := by
  intro f x y
  exact (MapTable.graph_iff t.val.1.2.1.2.2.2.1 i x y).trans
    (show Function.Injective (Forward.result (D := Y.record.basic.names) (f.val.law.index i))
      from fun _ _ h => eq_of_heq (Forward.result.inj h).2).eq_iff.symm

/-- A detector name is an independent argument. -/
theorem detector_slot (i : X.record.basic.names.law.Index) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Detector i)
      (y : Y.record.basic.names.law.Detector (f.val.law.index i)),
    t.val.1.2.1.2.2.2.2.graph i x y ↔
      answer f (.forward (.detector i x) (.detector (f.val.law.index i) y)) := by
  intro f x y
  exact (MapTable.graph_iff t.val.1.2.1.2.2.2.2 i x y).trans
    (show Function.Injective (Forward.detector (D := Y.record.basic.names) (f.val.law.index i))
      from fun _ _ h => eq_of_heq (Forward.detector.inj h).2).eq_iff.symm

/-- The index of a functional invariant is retained after quotienting. -/
theorem quantity_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Quantity)
      (y : Y.record.basic.names.law.Quantity),
    t.val.1.2.2.1.graph () x y ↔
      answer f (.forward (.quantity x) (.quantity y)) := by
  intro f x y
  exact tagged t.val.1.2.2.1 Forward.quantity
    (fun _ _ h => Forward.quantity.inj h) x y

/-- Predicate indices remain directed. -/
theorem predicate_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Predicate)
      (y : Y.record.basic.names.law.Predicate),
    t.val.1.2.2.2.1.graph () x y ↔
      answer f (.forward (.predicate x) (.predicate y)) := by
  intro f x y
  exact tagged t.val.1.2.2.2.1 Forward.predicate
    (fun _ _ h => Forward.predicate.inj h) x y

/-- The directed axis graph need not be a bijection. -/
theorem signature_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Axis)
      (y : Y.record.basic.names.law.Axis),
    t.val.1.2.2.2.2.1.graph () x y ↔
      answer f (.forward (.signature x) (.signature y)) := by
  intro f x y
  exact tagged t.val.1.2.2.2.2.1 Forward.signature
    (fun _ _ h => Forward.signature.inj h) x y

/-- Both coordinate graphs over the selected axis. -/
theorem coordinate_slots (i : X.record.basic.names.law.Axis) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.law.Coordinate i)
      (y : Y.record.basic.names.law.Coordinate (f.val.law.axis i)),
    let p := answer f (.forward (.coordinate i x) (.coordinate (f.val.law.axis i) y))
    ((t.val.1.2.2.2.2.2 i).val.1.graph () x y ↔ p) ∧
      ((t.val.1.2.2.2.2.2 i).val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired (t.val.1.2.2.2.2.2 i) (Forward.coordinate (f.val.law.axis i))
    (fun _ _ h => eq_of_heq (Forward.coordinate.inj h).2) x y

/-- Names in the forward context graph. -/
theorem context_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Ctx)
      (y : Y.record.basic.names.Ctx),
    t.val.2.1.1.1.1.graph () x y ↔
      answer f (.forward (.context x) (.context y)) := by
  intro f x y
  exact tagged t.val.2.1.1.1.1 Forward.context
    (fun _ _ h => Forward.context.inj h) x y

/-- The action on context arrows includes both forward endpoints. -/
theorem arrow_slot (i j : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Arrow i j)
      (y : Y.record.basic.names.Arrow (f.val.context.arrows.obj i) (f.val.context.arrows.obj j)),
    (t.val.2.1.1.1.2 i j).graph () x y ↔
      answer f (.forward (.arrow i j x)
        (.arrow (f.val.context.arrows.obj i) (f.val.context.arrows.obj j) y)) := by
  intro f x y
  exact tagged (t.val.2.1.1.1.2 i j)
    (Forward.arrow (f.val.context.arrows.obj i) (f.val.context.arrows.obj j))
    (fun _ _ h => eq_of_heq (Forward.arrow.inj h).2.2) x y

/-- The ring isomorphism has two underlying observable graphs. -/
theorem observable_slots (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Obs i)
      (y : Y.record.basic.names.Obs (f.val.context.arrows.obj i)),
    let p := answer f (.forward (.observable i x) (.observable (f.val.context.arrows.obj i) y))
    ((t.val.2.1.1.2 i).val.val.1.graph () x y ↔ p) ∧
      ((t.val.2.1.1.2 i).val.val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired (t.val.2.1.1.2 i).val (Forward.observable (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.observable.inj h).2) x y

/-- Coefficients still travel forwards. -/
theorem coefficient_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.Coeff)
      (y : Y.record.basic.names.Coeff),
    t.val.2.2.2.1.val.graph () x y ↔
      answer f (.forward (.coefficient x) (.coefficient y)) := by
  intro f x y
  exact tagged t.val.2.2.2.1.val Forward.coefficient
    (fun _ _ h => Forward.coefficient.inj h) x y

/-- Names in the separate return graph. -/
theorem return_context_slot :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : Y.record.basic.names.Ctx)
      (y : X.record.basic.names.Ctx),
    t.val.2.2.1.1.graph () x y ↔
      answer f (.reverse (.context x) (.context y)) := by
  intro f x y
  exact tagged t.val.2.2.1.1 Reverse.context
    (fun _ _ h => Reverse.context.inj h) x y

/-- The return arrow graph uses the two return endpoints. -/
theorem return_arrow_slot (i j : Y.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : Y.record.basic.names.Arrow i j)
      (y : X.record.basic.names.Arrow (f.val.back.obj i) (f.val.back.obj j)),
    (t.val.2.2.1.2 i j).graph () x y ↔
      answer f (.reverse (.arrow i j x) (.arrow (f.val.back.obj i) (f.val.back.obj j) y)) := by
  intro f x y
  exact tagged (t.val.2.2.1.2 i j) (Reverse.arrow (f.val.back.obj i) (f.val.back.obj j))
    (fun _ _ h => eq_of_heq (Reverse.arrow.inj h).2.2) x y

end Common

section

variable {X Y : SignedRecord.{u,v} .fixed glue diagrams L}
  (t : (SignedRecord.comparisons X Y).Data)

/-- One directed graph on the realization support carrier. -/
theorem support_fixed_slot (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.real.Support i)
      (y : Y.record.basic.names.real.Support (f.val.context.arrows.obj i)),
    (t.val.2.1.2.1 i).graph () x y ↔
      answer f (.forward (.support i x) (.support (f.val.context.arrows.obj i) y)) := by
  intro f x y
  exact tagged (t.val.2.1.2.1 i) (Forward.support (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.support.inj h).2) x y

/-- One directed graph on the realization axis carrier. -/
theorem axis_fixed_slot (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.real.Axis i)
      (y : Y.record.basic.names.real.Axis (f.val.context.arrows.obj i)),
    (t.val.2.1.2.2.1 i).graph () x y ↔
      answer f (.forward (.axis i x) (.axis (f.val.context.arrows.obj i) y)) := by
  intro f x y
  exact tagged (t.val.2.1.2.2.1 i) (Forward.axis (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.axis.inj h).2) x y

/-- One directed graph on the realization observable carrier. -/
theorem realized_fixed_slot (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.real.Observable i)
      (y : Y.record.basic.names.real.Observable (f.val.context.arrows.obj i)),
    (t.val.2.1.2.2.2 i).graph () x y ↔
      answer f (.forward (.realized i x) (.realized (f.val.context.arrows.obj i) y)) := by
  intro f x y
  exact tagged (t.val.2.1.2.2.2 i) (Forward.realized (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.realized.inj h).2) x y

end

section

variable {X Y : SignedRecord.{u,v} .explicit glue diagrams L}
  (t : (SignedRecord.comparisons X Y).Data)

/-- Two mutually inverse graphs on the realization support carrier. -/
theorem support_explicit_slots (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.real.Support i)
      (y : Y.record.basic.names.real.Support (f.val.context.arrows.obj i)),
    let p := answer f (.forward (.support i x) (.support (f.val.context.arrows.obj i) y))
    ((t.val.2.1.2.1 i).val.1.graph () x y ↔ p) ∧
      ((t.val.2.1.2.1 i).val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired (t.val.2.1.2.1 i) (Forward.support (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.support.inj h).2) x y

/-- Two mutually inverse graphs on the realization axis carrier. -/
theorem axis_explicit_slots (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.real.Axis i)
      (y : Y.record.basic.names.real.Axis (f.val.context.arrows.obj i)),
    let p := answer f (.forward (.axis i x) (.axis (f.val.context.arrows.obj i) y))
    ((t.val.2.1.2.2.1 i).val.1.graph () x y ↔ p) ∧
      ((t.val.2.1.2.2.1 i).val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired (t.val.2.1.2.2.1 i) (Forward.axis (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.axis.inj h).2) x y

/-- Two mutually inverse graphs on the realization observable carrier. -/
theorem realized_explicit_slots (i : X.record.basic.names.Ctx) :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : X.record.basic.names.real.Observable i)
      (y : Y.record.basic.names.real.Observable (f.val.context.arrows.obj i)),
    let p := answer f (.forward (.realized i x) (.realized (f.val.context.arrows.obj i) y))
    ((t.val.2.1.2.2.2 i).val.1.graph () x y ↔ p) ∧
      ((t.val.2.1.2.2.2 i).val.2.graph () y x ↔ p) := by
  intro f x y
  exact paired (t.val.2.1.2.2.2 i) (Forward.realized (f.val.context.arrows.obj i))
    (fun _ _ h => eq_of_heq (Forward.realized.inj h).2) x y

end

end SHIGURE.Reconstruction.Geometry.SignedQuery
