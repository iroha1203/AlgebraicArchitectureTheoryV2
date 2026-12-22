import Formal.SHIGURE.Part7.LocalReconstruction.GeometryComparison
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor

/-! # The category isomorphism for complete geometry records (Example 22.2b)

## Implementation notes

A local object stores only the dependent sum of primitive tables.
For each pair of local objects the reconstructed lower entries fix the
component graph types. Composition reads singleton outputs, composes
the individual components, and restricts their graphs back to all finite
supports. Formula (22.1) is verified below on the source graph, which
may identify distinct inputs. The comparison equivalence uses the same
inverse for every component and retains all inverse slots where required.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- Local objects consist of independent finite tables and their point tests. -/
structure LocalRecord (m : Mode) (glue : Bool) (L : Type u) where
  /-- The carrier names and data, in dependency order. -/
  tables : (Record.rows.{u,v} m glue L).Data

namespace LocalRecord

variable {m : Mode} {glue : Bool} {L : Type u}

/-- The local object carries precisely the prescribed primitive table family. -/
def asRows (m : Mode) (glue : Bool) (L : Type u) :
    LocalRecord.{u,v} m glue L ≃ (Record.rows.{u,v} m glue L).Data :=
  ⟨fun X => X.tables, fun t => ⟨t⟩, fun _ => rfl, fun _ => rfl⟩

/-- The two object readings. Neither direction presupposes essential surjectivity. -/
def objects (m : Mode) (glue : Bool) (L : Type u) :
    LocalRecord.{u,v} m glue L ≃ Record.{u,v} m glue L :=
  (asRows.{u,v} m glue L).trans (Record.rows.{u,v} m glue L).assemble

/-- The recovered named record. -/
def realize (X : LocalRecord.{u,v} m glue L) : Record.{u,v} m glue L :=
  (objects.{u,v} m glue L).toFun X

/-- The table family for every original object. -/
def read (X : Record.{u,v} m glue L) : LocalRecord.{u,v} m glue L :=
  (objects.{u,v} m glue L).invFun X

/-- All graph types are fixed by recovered values at the two endpoints. -/
def comparisons (X Y : LocalRecord.{u,v} m glue L) : Rows (X.realize ⟶ Y.realize) :=
  (Components.rows X.realize Y.realize).check Components.Valid

/-- The local category with componentwise graph composition in either mode. -/
instance category : Category.{max u v} (LocalRecord.{u,v} m glue L) where
  Hom X Y := (comparisons X Y).Data
  id X := (comparisons X X).assemble.symm (𝟙 X.realize)
  comp {X Y Z} f g := (comparisons X Z).assemble.symm
    ((comparisons X Y).assemble f ≫ (comparisons Y Z).assemble g)
  id_comp {X Y} f := by
    apply (comparisons X Y).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.id_comp]
  comp_id {X Y} f := by
    apply (comparisons X Y).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.comp_id]
  assoc {X Y Z W} f g h := by
    apply (comparisons X W).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.assoc]

/-- The assembly functor computes the unique component values on all the graph slots. -/
def assembly (m : Mode) (glue : Bool) (L : Type u) :
    LocalRecord.{u,v} m glue L ⥤ Record.{u,v} m glue L where
  obj X := X.realize
  map {X Y} f := (comparisons X Y).assemble f
  map_id X := (comparisons X X).assemble.apply_symm_apply _
  map_comp {X Y Z} f g := (comparisons X Z).assemble.apply_symm_apply
    ((comparisons X Y).assemble f ≫ (comparisons Y Z).assemble g)

/-- Every comparison of the assembled objects is recovered uniquely. -/
def fullyFaithful (m : Mode) (glue : Bool) (L : Type u) :
    (assembly.{u,v} m glue L).FullyFaithful where
  preimage {X Y} f := (comparisons X Y).assemble.symm f
  map_preimage {X Y} f := (comparisons X Y).assemble.apply_symm_apply f
  preimage_map {X Y} f := (comparisons X Y).assemble.symm_apply_apply f

/-- Assembly separates the independent primitive answers. -/
theorem realize_injective :
    Function.Injective (realize : LocalRecord.{u,v} m glue L → Record.{u,v} m glue L) :=
  (objects.{u,v} m glue L).injective

/-- Assembly of the primitive tables gives the original named record. -/
theorem realize_read (X : Record.{u,v} m glue L) : (read X).realize = X := by
  unfold realize read
  exact (objects.{u,v} m glue L).right_inv X

/-- Every assembled object keeps all its original table entries. -/
theorem read_realize (X : LocalRecord.{u,v} m glue L) : read X.realize = X :=
  realize_injective (realize_read X.realize)

/-- The original and local categories are strictly isomorphic with their given names. -/
def iso (m : Mode) (glue : Bool) (L : Type u) :
    Cat.of (Record.{u,v} m glue L) ≅ Cat.of (LocalRecord.{u,v} m glue L) :=
  ReadingFunctor.iso (fullyFaithful.{u,v} m glue L) read realize_read read_realize

/-- Formula (22.2) on any pair of original records, with all noninvertible comparisons. -/
def homEquiv (X Y : Record.{u,v} m glue L) : (X ⟶ Y) ≃ (read X ⟶ read Y) :=
  (Cat.equivOfIso (iso m glue L)).fullyFaithfulFunctor.homEquiv

variable {X Y Z : LocalRecord.{u,v} m glue L}

/-- The entire source graph can be queried without assembling the comparison. -/
def sourceGraph (f : X ⟶ Y) : FunctionGraph X.realize.names.Source Y.realize.names.Source :=
  f.val.1.1.1

/-- Every membership bit is retained on the directed source comparison. -/
theorem source_slot (f : X ⟶ Y) (x : X.realize.names.Source) (y : Y.realize.names.Source) :
    (sourceGraph f).graph () x y ↔ ((assembly m glue L).map f).val.base.source x = y :=
  FunctionGraph.mem_iff _ _ _

/-- The identity is the entire diagonal graph on the recovered source. -/
theorem source_id (X : LocalRecord.{u,v} m glue L) (x y : X.realize.names.Source) :
    (sourceGraph (𝟙 X)).graph () x y ↔ x = y :=
  (source_slot (𝟙 X) x y).trans (iff_of_eq (congrArg
    (fun f : X.realize ⟶ X.realize => f.val.base.source x = y) ((assembly m glue L).map_id X)))

/-- Composition really is existential composition on an arbitrary, possibly nonsurjective
or noninjective component, even across different source types. -/
theorem source_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.realize.names.Source)
    (z : Z.realize.names.Source) :
    (sourceGraph (f ≫ g)).graph () x z ↔
      ∃ y, (sourceGraph f).graph () x y ∧ (sourceGraph g).graph () y z := by
  simp only [source_slot, Functor.map_comp]
  constructor
  · intro h
    exact ⟨_, rfl, h⟩
  · rintro ⟨_, rfl, h⟩
    exact h

/-- Both round trips preserve complete finite query families for every fixed pair. -/
theorem map_roundTrips (f : X ⟶ Y) (g : X.realize ⟶ Y.realize) :
    (fullyFaithful m glue L).preimage ((assembly m glue L).map f) = f ∧
      (assembly m glue L).map ((fullyFaithful m glue L).preimage (X := X) (Y := Y) g) = g :=
  ⟨(fullyFaithful m glue L).preimage_map f, (fullyFaithful m glue L).map_preimage g⟩

end LocalRecord

end SHIGURE.Reconstruction.Geometry
