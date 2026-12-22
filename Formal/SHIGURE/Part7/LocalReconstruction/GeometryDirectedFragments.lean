import Formal.SHIGURE.Part7.LocalReconstruction.GeometryAdditionalChoices
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLocalRefined
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryPointGraphs

/-! # Finite fragments for directed comparison classes (Example 22.2b)

## Implementation notes

For the directed convention all dependent points travel forwards, including
the chart coordinates. One intermediate point suffices for each requested
pair. Apply this to local classes via the actual assembly functor. The
functor forgetting only intersection names keeps exactly the same point
graphs, even when the test on those names excludes some comparisons.
-/

noncomputable section

universe u v i j

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory

variable {L : Type u} {m : Mode} {glue : Bool}

/-- A query about two directed points at named objects. -/
abbrev PairAt (X Y : Record.{u,v} m glue L) := Point X.names × Point Y.names

namespace Choices

variable {C : Type i} [Category.{j} C] (P : Choices C) (F : C ⥤ Record.{u,v} m glue L)
  {X Y Z : C}

/-- Point map of the recovered directed comparison, on the actual quotient. -/
def points (a : P.Arrows X Y) :
    Point (F.obj X).names → Point (F.obj Y).names :=
  (F.map (P.erase X Y a)).val.move

/-- All points of the identity are fixed, including dependent names. -/
theorem points_identity (X : C) (x : Point (F.obj X).names) :
    P.points F (P.identity X) x = x := by
  rw [points, erase_identity, F.map_id]
  exact Components.move_identity (F.obj X) x

/-- The unique intermediate point includes the endpoints of an operation. -/
theorem points_multiply (a : P.Arrows X Y) (b : P.Arrows Y Z) (x : Point (F.obj X).names) :
    P.points F (P.multiply a b) x = P.points F b (P.points F a x) := by
  rw [points, erase_multiply, F.map_comp]
  exact Components.move_comp (F.map (P.erase _ _ a)).val (F.map (P.erase _ _ b)).val x

/-- Pinning two graph entries per output pair suffices to preserve every
answer in a finite fragment, with arbitrary changes elsewhere. -/
theorem finite_points (a : P.Arrows X Y) (b : P.Arrows Y Z)
    (S : Finset (PairAt (F.obj X) (F.obj Z))) :
    ∃ (D : Finset (PairAt (F.obj X) (F.obj Y))) (E : Finset (PairAt (F.obj Y) (F.obj Z))),
    ∀ (a' : P.Arrows X Y) (b' : P.Arrows Y Z),
      (∀ p ∈ D, P.points F a p.1 = p.2 ↔ P.points F a' p.1 = p.2) →
      (∀ p ∈ E, P.points F b p.1 = p.2 ↔ P.points F b' p.1 = p.2) →
      ∀ p ∈ S, P.points F (P.multiply a b) p.1 = p.2 ↔
        P.points F (P.multiply a' b') p.1 = p.2 := by
  classical
  refine ⟨S.image (fun p => (p.1, P.points F a p.1)),
    S.image (fun p => (P.points F a p.1, P.points F b (P.points F a p.1))), ?_⟩
  intro a' b' ha hb p hp
  have h : P.points F a' p.1 = P.points F a p.1 :=
    (ha _ (Finset.mem_image_of_mem _ hp)).mp rfl
  have k : P.points F b' (P.points F a p.1) = P.points F b (P.points F a p.1) :=
    (hb _ (Finset.mem_image_of_mem _ hp)).mp rfl
  rw [points_multiply, points_multiply, h, k]

end Choices

/-- With ordinary local quotient classes the tests are the original joint
graph entries before any auxiliary presentation was selected. -/
theorem LocalRecord.points_iff {X Y : LocalRecord.{u,v} m glue L}
    (a : (Auxiliary.tables m glue L).Arrows X Y) (p : PairAt X.realize Y.realize) :
    (Auxiliary.tables m glue L).points (LocalRecord.assembly m glue L) a p.1 = p.2 ↔
      (LocalRecord.pointGraph ((Auxiliary.tables m glue L).erase X Y a)).graph () p.1 p.2 :=
  (LocalRecord.point_slot _ _ _).symm

/-- If the table presentation has additional tests, its fragment still
agrees with the assembled class after keeping the underlying record.
This applies in particular to the functor forgetting intersection names. -/
theorem ChoiceTables.points_iff {C : Type i} [Category.{j} C]
    (Q : ChoiceTables C) (P : TablePresentation C) (F : C ⥤ Record.{u,v} m glue L)
    {X Y : P.Object} (a : (Q.tables P).Arrows X Y)
    (p : PairAt (F.obj (P.realize X)) (F.obj (P.realize Y))) :
    (Q.tables P).points (P.assembly ⋙ F) a p.1 = p.2 ↔
      (F.map (Q.native.erase _ _ (Q.classes P X Y a))).val.move p.1 = p.2 := by
  rw [ChoiceTables.erase_classes]
  rfl

/-- After recording intersections, the tests use the principal map of each
local class and retain every coordinate of its underlying comparison. -/
theorem LocalRefined.points_iff (m : Mode) (glue : Bool) (L : Type u) :
    let P := Refined.presentation.{u,v} m glue L
    let Q := Refined.choices.{u,v} m glue L
    let F := Refined.forget.{u,v} m glue L
    ∀ {X Y : P.Object} (a : (Q.tables P).Arrows X Y)
      (p : PairAt (F.obj (P.realize X)) (F.obj (P.realize Y))),
    (Q.tables P).points (P.assembly ⋙ F) a p.1 = p.2 ↔
      (F.map (Q.native.erase _ _ (Q.classes P X Y a))).val.move p.1 = p.2 :=
  ChoiceTables.points_iff (Refined.choices m glue L) (Refined.presentation m glue L)
    (Refined.forget m glue L)

end SHIGURE.Reconstruction.Geometry
