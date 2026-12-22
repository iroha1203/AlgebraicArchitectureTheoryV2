import Formal.SHIGURE.Part7.LocalReconstruction.GeometryAuxiliary
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRowCategories

/-! # Graph formats for the choices forgotten by geometry comparisons

## Implementation notes

The extra test on a principal comparison can depend on the conventions
for both context directions and on how intersection names are compared.
We first reconstruct the principal map. A representative then stores
just the inverse graph tables of an identification for this very map.
This gives a comparison before quotienting. The map induced on classes
is proved equal to the inverse of the lifted categorical isomorphism.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- A family of presentation choices and their independent primitive answers. -/
structure ChoiceTables (C : Type u) [Category.{v} C] where
  /-- The auxiliary data on original comparisons. -/
  native : Choices C
  /-- One row format for the auxiliary data at each given comparison. -/
  fields : ∀ {X Y : C} (f : X ⟶ Y), Rows.{v,v} (native.val.Extra f)

namespace ChoiceTables

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  (Q : ChoiceTables C)

/-- Pull back the extra data along a functor retaining all relevant components. -/
def along (F : D ⥤ C) : ChoiceTables D where
  native :=
    ⟨{ Extra := fun f => Q.native.val.Extra (F.map f)
       unit := fun X => by
         rw [CategoryTheory.Functor.map_id]
         exact Q.native.val.unit _
       comp := fun f g a b => by
         rw [Functor.map_comp]
         exact Q.native.val.comp _ _ a b },
      fun f => Q.native.available (F.map f)⟩
  fields f := Q.fields (F.map f)

variable (P : TablePresentation C)

/-- On tables use the graph answers for the principal comparison computed from
the component tables. Neither a global witness nor its uniqueness is assumed. -/
def tables : Choices P.Object where
  val :=
    { Extra := fun f => (Q.fields (P.assembly.map f)).Data
      unit := fun X => by
        rw [CategoryTheory.Functor.map_id]
        exact (Q.fields _).assemble.symm (Q.native.val.unit _)
      comp := fun f g a b => by
        rw [Functor.map_comp]
        exact (Q.fields _).assemble.symm (Q.native.val.comp _ _
          ((Q.fields (P.assembly.map f)).assemble a) ((Q.fields (P.assembly.map g)).assemble b)) }
  property := fun f => (Q.native.available _).map (Q.fields (P.assembly.map f)).assemble.symm

variable (X Y Z : P.Object)

/-- Reconstruction includes both the principal comparison and the chosen auxiliary data. -/
def representatives :
    (Q.tables P).Representative X Y ≃ Q.native.Representative (P.realize X) (P.realize Y) :=
  Equiv.sigmaCongr (P.comparisons X Y).assemble fun f => (Q.fields (P.assembly.map f)).assemble

/-- The comparison of representatives preserves and reflects principal equality. -/
theorem representatives_same (a b : (Q.tables P).Representative X Y) :
    ((Q.tables P).same X Y).r a b ↔
      (Q.native.same (P.realize X) (P.realize Y)).r
        (Q.representatives P X Y a) (Q.representatives P X Y b) :=
  (Equiv.apply_eq_iff_eq (P.comparisons X Y).assemble).symm

/-- Exact descent of representative comparison to the two quotients. -/
def classes :
    (Q.tables P).Arrows X Y ≃ Q.native.Arrows (P.realize X) (P.realize Y) :=
  Quotient.congr (Q.representatives P X Y) (Q.representatives_same P X Y)

/-- Both orders of reconstruction and erasure give the same original comparison. -/
theorem erase_classes (a : (Q.tables P).Arrows X Y) :
    Q.native.erase (P.realize X) (P.realize Y) (Q.classes P X Y a) =
      P.assembly.map ((Q.tables P).erase X Y a) :=
  Quotient.inductionOn a fun _ => rfl

/-- The descended map preserves the class of the identity presentation. -/
theorem classes_identity :
    Q.classes P X X ((Q.tables P).identity X) = Q.native.identity (P.realize X) := by
  apply (Q.native.erase _ _).injective
  rw [erase_classes, Choices.erase_identity, Choices.erase_identity, CategoryTheory.Functor.map_id]
  rfl

/-- Composing the chosen representatives and passing to classes respects assembly. -/
theorem classes_multiply (a : (Q.tables P).Arrows X Y) (b : (Q.tables P).Arrows Y Z) :
    Q.classes P X Z ((Q.tables P).multiply a b) =
      Q.native.multiply (Q.classes P X Y a) (Q.classes P Y Z b) := by
  apply (Q.native.erase _ _).injective
  rw [erase_classes, Choices.erase_multiply, Choices.erase_multiply, Functor.map_comp,
    erase_classes, erase_classes]

/-- Isomorphism of categories after imposing the two principal-component relations. -/
def iso : Cat.of Q.native.Object ≅ Cat.of (Q.tables P).Object :=
  Q.native.liftIso (Q.tables P) P.iso

/-- The isomorphism on classes acts precisely by the explicit reading on representatives. -/
theorem invHomEquiv_eq :
    Q.native.invHomEquiv (Q.tables P) P.iso X Y = Q.classes P X Y := by
  apply Equiv.ext
  intro a
  exact Q.native.invHomEquiv_apply_eq (Q.tables P) P.iso
    (A := X) (B := Y) a (Q.classes P X Y a) (Q.erase_classes P X Y a)

end ChoiceTables

end SHIGURE.Reconstruction.Geometry
