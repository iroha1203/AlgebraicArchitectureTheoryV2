import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRowCategories
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedMaps

/-! # Reconstruction with a complete intersection table (Example 22.2b)

## Implementation notes

A local object includes the graph on all triples, the field questions and
the comparison flags. Local morphisms are the same component tables as
for named diagrams with one extra test. Dropping this test gives an actual
functor to the original comparison tables and commutes with assembly.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

/-- Both row formats arise from the actual intersection queries and component tests. -/
def Refined.presentation (m : Mode) (glue : Bool) (L : Type u) :
    TablePresentation (Refined.{u,v} m glue L) :=
  ⟨Refined.rows m glue L, Refined.comparisons⟩

/-- Local geometry objects include all negative answers about candidate intersections. -/
abbrev LocalRefined (m : Mode) (glue : Bool) (L : Type u) :=
  (Refined.presentation.{u,v} m glue L).Object

namespace LocalRefined

variable {m : Mode} {glue : Bool} {L : Type u}

/-- Recover both the named diagrams and the intersection assignments. -/
def realize (X : LocalRefined.{u,v} m glue L) : Refined.{u,v} m glue L :=
  (Refined.presentation m glue L).realize X

/-- Read all primitive fields and candidate probes. -/
def read (X : Refined.{u,v} m glue L) : LocalRefined.{u,v} m glue L :=
  (Refined.presentation m glue L).read X

/-- Assemble the graph slots with the chosen-intersection test. -/
def assembly (m : Mode) (glue : Bool) (L : Type u) :
    LocalRefined.{u,v} m glue L ⥤ Refined.{u,v} m glue L :=
  (Refined.presentation m glue L).assembly

/-- The category isomorphism for both raw conventions and either gluing requirement. -/
def iso (m : Mode) (glue : Bool) (L : Type u) :
    Cat.of (Refined.{u,v} m glue L) ≅ Cat.of (LocalRefined.{u,v} m glue L) :=
  (Refined.presentation m glue L).iso

/-- Every comparison of the original records is read with its two endpoints. -/
def homEquiv (X Y : Refined.{u,v} m glue L) : (X ⟶ Y) ≃ (read X ⟶ read Y) :=
  (Refined.presentation m glue L).homEquiv X Y

/-- Drop the choice of intersections and read the remaining records. -/
def forget (m : Mode) (glue : Bool) (L : Type u) :
    LocalRefined.{u,v} m glue L ⥤ LocalRecord.{u,v} m glue L :=
  assembly m glue L ⋙ Refined.forget m glue L ⋙ (LocalRecord.iso m glue L).hom.toFunctor

/-- Forgetting at the graph level commutes with assembly on objects and arrows. -/
theorem forget_assembly (m : Mode) (glue : Bool) (L : Type u) :
    forget.{u,v} m glue L ⋙ LocalRecord.assembly m glue L =
      assembly m glue L ⋙ Refined.forget m glue L := by
  have h := congrArg Cat.Hom.toFunctor (LocalRecord.iso.{u,v} m glue L).hom_inv_id
  change (LocalRecord.iso m glue L).hom.toFunctor ⋙ LocalRecord.assembly m glue L = 𝟭 (Record.{u,v} m glue L) at h
  unfold forget
  rw [Functor.assoc, Functor.assoc, h]
  rfl

/-- Reading the refined data and then assembling keeps all intersection choices. -/
theorem realize_read (X : Refined.{u,v} m glue L) : realize (read X) = X :=
  (Refined.presentation m glue L).realize_read X

/-- Every accepted answer tuple, including the field flags, is recovered. -/
theorem read_realize (X : LocalRefined.{u,v} m glue L) : read (realize X) = X :=
  (Refined.presentation m glue L).read_realize X

/-- The square also commutes on complete readings of objects and comparisons. -/
theorem read_forget (m : Mode) (glue : Bool) (L : Type u) :
    (iso.{u,v} m glue L).hom.toFunctor ⋙ forget m glue L =
      Refined.forget m glue L ⋙ (LocalRecord.iso m glue L).hom.toFunctor := by
  have h := congrArg Cat.Hom.toFunctor (iso.{u,v} m glue L).hom_inv_id
  change (iso m glue L).hom.toFunctor ⋙ assembly m glue L = 𝟭 (Refined.{u,v} m glue L) at h
  unfold forget
  rw [← Functor.assoc, h]
  exact Functor.id_comp (Refined.forget m glue L ⋙ (LocalRecord.iso m glue L).hom.toFunctor)

end LocalRefined

end SHIGURE.Reconstruction.Geometry
