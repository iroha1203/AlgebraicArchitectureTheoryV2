import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChoiceTables
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLocalRefined
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedCategory

/-! # Witness choices with intersection and return data (Example 22.2b)

## Implementation notes

The intersection test and the two context functors do not select
identifications of invariant values. In both cases the only extra
answers are the two graphs of each such identification. They must use
the same principal quantities and object map as the rest of the record.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- Lift the primitive answer type and its recovered values by the same universe. -/
def Rows.raised {A : Type u} (p : Rows.{u,u} A) : Rows.{max u v,max u v} (ULift.{v} A) :=
  ⟨ULift.{v} p.Data, Equiv.ulift.trans (p.assemble.trans Equiv.ulift.symm)⟩

/-- The graph format of invariant identifications for ordinary comparisons. -/
def Auxiliary.format (m : Mode) (glue : Bool) (L : Type u) :
    ChoiceTables (Record.{u,v} m glue L) where
  native := native m glue L
  fields f := (rows f).raised

/-- Requiring the chosen intersection names to commute leaves the same available choices. -/
def Refined.choices (m : Mode) (glue : Bool) (L : Type u) :
    ChoiceTables (Refined.{u,v} m glue L) :=
  (Auxiliary.format m glue L).along (Refined.forget m glue L)

namespace SignedRecord

/-- The invariant identifications depend on the principal object and quantity graphs. -/
abbrev Witness {m : Mode} {glue diagrams : Bool} {L : Type u}
    {X Y : SignedRecord.{u,v} m glue diagrams L} (f : X ⟶ Y) :=
  LawMap.Witness f.val.law.toLaw f.val.base.objects.obj
    X.record.basic.data.quantities Y.record.basic.data.quantities

/-- In the signed comparison the auxiliary graphs can be composed without
choosing any inverse to the source, structure object or coefficient maps. -/
def choices (m : Mode) (glue diagrams : Bool) (L : Type u) :
    ChoiceTables (SignedRecord.{u,v} m glue diagrams L) where
  native :=
    { Extra := fun f => ULift.{v} (Witness f)
      available := fun f => (LawMap.Witness.exists_of_preserves f.property.law).map ULift.up
      unit := fun X => ⟨LawMap.Witness.identity X.record.basic.data.quantities⟩
      comp := fun _ _ a b => ⟨a.down.comp b.down⟩ }
  fields {X Y} f :=
    (LawMap.Witness.rows f.val.law.toLaw f.val.base.objects.obj
      X.record.basic.data.quantities Y.record.basic.data.quantities).raised

end SignedRecord

end SHIGURE.Reconstruction.Geometry
