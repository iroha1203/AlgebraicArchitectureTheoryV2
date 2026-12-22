import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedConditions

/-! # Categories for signed comparisons of geometry records (Example 22.2b)

## Implementation notes

Several notions of comparison apply to the same six-layer objects. Use a
separate object type for the two-context convention to keep category
instances unambiguous. The diagram parameter controls preservation of
specified families of arrows. The gluing parameter controls extension on
the object side and is logically independent.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- The comparison convention changes no primitive object entries. -/
structure SignedRecord (m : Mode) (glue diagrams : Bool) (L : Type u) where
  /-- Six layers including all chosen intersections and their primitive tests. -/
  record : Refined.{u,v} m glue L

namespace SignedRecord

variable {m : Mode} {glue diagrams : Bool} {L : Type u}

/-- All objects are still read by the six layers and the triple queries. -/
def rows (m : Mode) (glue diagrams : Bool) (L : Type u) :
    Rows (SignedRecord.{u,v} m glue diagrams L) :=
  (Refined.rows.{u,v} m glue L).pack
    ⟨SignedRecord.mk, SignedRecord.record, fun _ => rfl, fun _ => rfl⟩

/-- Forward and backward graph composition with no extra witness added to equality. -/
instance category : Category.{max u v} (SignedRecord.{u,v} m glue diagrams L) where
  Hom X Y := {a : SignedMap X.record Y.record // a.Valid diagrams}
  id X := ⟨SignedMap.identity X.record, SignedMap.valid_id _ _⟩
  comp a b := ⟨a.val.comp b.val, a.property.comp b.property⟩
  id_comp a := Subtype.ext (SignedMap.id_comp a.val)
  comp_id a := Subtype.ext (SignedMap.comp_id a.val)
  assoc a b c := Subtype.ext (SignedMap.assoc a.val b.val c.val)

/-- The comparison format tests the independent graph outputs directly. -/
def comparisons (X Y : SignedRecord.{u,v} m glue diagrams L) : Rows (X ⟶ Y) :=
  (SignedMap.rows X.record Y.record).check (fun a => a.Valid diagrams)

/-- The graph on names used by all forward components. -/
theorem forward_slot {X Y : SignedRecord.{u,v} m glue diagrams L}
    (t : (comparisons X Y).Data) (i : X.record.basic.names.Ctx) (j : Y.record.basic.names.Ctx) :
    t.val.2.1.1.1.1.graph () i j ↔
      ((comparisons X Y).assemble t).val.context.arrows.obj i = j :=
  FunctionGraph.mem_iff _ _ _

/-- The separately supplied graph on target names, queried even outside the forward image. -/
theorem backward_slot {X Y : SignedRecord.{u,v} m glue diagrams L}
    (t : (comparisons X Y).Data) (i : X.record.basic.names.Ctx) (j : Y.record.basic.names.Ctx) :
    t.val.2.2.1.1.graph () j i ↔ ((comparisons X Y).assemble t).val.back.obj j = i :=
  FunctionGraph.mem_iff _ _ _

/-- Every pair of checked graphs induces an actual equivalence of context categories. -/
def contexts {X Y : SignedRecord.{u,v} m glue diagrams L} (f : X ⟶ Y) :
    letI := X.record.basic.data.context.compose.category X.record.basic.valid.context.category
    letI := Y.record.basic.data.context.compose.category Y.record.basic.valid.context.category
    X.record.basic.names.Ctx ≌ Y.record.basic.names.Ctx :=
  f.property.returns.equivalence X.record.basic.valid.context.category
    Y.record.basic.valid.context.category

/-- The context equivalence uses exactly the two given maps on names. -/
theorem context_slots {X Y : SignedRecord.{u,v} m glue diagrams L}
    (t : (comparisons X Y).Data) (i : X.record.basic.names.Ctx) (j : Y.record.basic.names.Ctx) :
    letI := X.record.basic.data.context.compose.category X.record.basic.valid.context.category
    letI := Y.record.basic.data.context.compose.category Y.record.basic.valid.context.category
    let e := contexts ((comparisons X Y).assemble t)
    (t.val.2.1.1.1.1.graph () i j ↔ e.functor.obj i = j) ∧
      (t.val.2.2.1.1.graph () j i ↔ e.inverse.obj j = i) :=
  ⟨forward_slot t i j, backward_slot t i j⟩

/-- Retain every graph and drop just the test on named diagrams. -/
def forgetDiagrams (m : Mode) (glue : Bool) (L : Type u) :
    SignedRecord.{u,v} m glue true L ⥤ SignedRecord.{u,v} m glue false L where
  obj X := ⟨X.record⟩
  map f := ⟨f.val, { f.property with chosen := fun h => nomatch h }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The loss of a preservation test never identifies two principal comparisons. -/
theorem forget_injective {X Y : SignedRecord.{u,v} m glue true L} :
    Function.Injective (fun f : X ⟶ Y => (forgetDiagrams m glue L).map f) := by
  intro f g h
  exact Subtype.ext (congrArg (fun a : (forgetDiagrams m glue L).obj X ⟶
    (forgetDiagrams m glue L).obj Y => a.val) h)

end SignedRecord

end SHIGURE.Reconstruction.Geometry
