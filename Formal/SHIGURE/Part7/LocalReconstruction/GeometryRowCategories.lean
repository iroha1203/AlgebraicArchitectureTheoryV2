import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor

/-! # Categories of objects and comparisons given by primitive row formats

## Implementation notes

In Example 22.2b, the chosen intersections change both the object format
and the tests on comparison rows. This construction uses the inverse
readings already proved for the two row formats. It does not require
that all comparisons are invertible. Keeping the formats as parameters
also keeps the proofs of the category laws independent of the size of
the dependent tuples of fields.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- Read objects first, then comparisons indexed by their recovered endpoints. -/
structure TablePresentation (C : Type u) [Category.{v} C] where
  /-- The object entries with their tests and inverse readings. -/
  objects : Rows.{u,u} C
  /-- The component entries at an arbitrary pair of objects. -/
  arrows : ∀ X Y : C, Rows.{v,v} (X ⟶ Y)

namespace TablePresentation

variable {C : Type u} [Category.{v} C] (P : TablePresentation C)

/-- An object has only the local entries as its data. -/
structure Object where
  /-- The complete tuple of responses in the given format. -/
  tables : P.objects.Data

/-- Reconstruct the original object from all responses. -/
def realize (X : P.Object) : C := P.objects.assemble X.tables

/-- Query a given original object. -/
def read (X : C) : P.Object := ⟨P.objects.assemble.symm X⟩

/-- Reconstruction of a reading recovers the object with all its names. -/
theorem realize_read (X : C) : P.realize (P.read X) = X :=
  P.objects.assemble.apply_symm_apply X

/-- A reading recovers every accepted table, including its negative answers. -/
theorem read_realize (X : P.Object) : P.read (P.realize X) = X :=
  congrArg (fun t => (⟨t⟩ : P.Object)) (P.objects.assemble.symm_apply_apply X.tables)

/-- The tests and graph slots only need the reconstructed endpoints. -/
def comparisons (X Y : P.Object) : Rows.{v,v} (P.realize X ⟶ P.realize Y) :=
  P.arrows (P.realize X) (P.realize Y)

/-- The local category uses the comparison tables with their induced composition. -/
instance category : Category.{v} P.Object where
  Hom X Y := (P.comparisons X Y).Data
  id X := (P.comparisons X X).assemble.symm (𝟙 (P.realize X))
  comp {X Y Z} f g := (P.comparisons X Z).assemble.symm
    ((P.comparisons X Y).assemble f ≫ (P.comparisons Y Z).assemble g)
  id_comp {X Y} f := by
    apply (P.comparisons X Y).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.id_comp]
  comp_id {X Y} f := by
    apply (P.comparisons X Y).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.comp_id]
  assoc {X Y Z W} f g h := by
    apply (P.comparisons X W).assemble.injective
    simp only [Equiv.apply_symm_apply, Category.assoc]

/-- Assembly on exactly the two prescribed row formats. -/
def assembly : P.Object ⥤ C where
  obj X := P.realize X
  map {X Y} f := (P.comparisons X Y).assemble f
  map_id X := (P.comparisons X X).assemble.apply_symm_apply _
  map_comp {X Y Z} f g := (P.comparisons X Z).assemble.apply_symm_apply
    ((P.comparisons X Y).assemble f ≫ (P.comparisons Y Z).assemble g)

/-- Both inverse readings on the Hom sets of the assembled objects. -/
def fullyFaithful : P.assembly.FullyFaithful where
  preimage {X Y} f := (P.comparisons X Y).assemble.symm f
  map_preimage {X Y} f := (P.comparisons X Y).assemble.apply_symm_apply f
  preimage_map {X Y} f := (P.comparisons X Y).assemble.symm_apply_apply f

/-- The map of local comparisons is the prescribed reconstruction, on the nose. -/
theorem assembly_map {X Y : P.Object} (f : X ⟶ Y) :
    P.assembly.map f = (P.comparisons X Y).assemble f := rfl

/-- The isomorphism uses the specified object reading as its forward map. -/
def iso : Cat.of C ≅ Cat.of P.Object :=
  ReadingFunctor.iso P.fullyFaithful P.read P.realize_read P.read_realize

/-- Formula (22.2) including all arrows between the original endpoints. -/
def homEquiv (X Y : C) : (X ⟶ Y) ≃ (P.read X ⟶ P.read Y) :=
  (Cat.equivOfIso P.iso).fullyFaithfulFunctor.homEquiv

end TablePresentation

end SHIGURE.Reconstruction.Geometry
