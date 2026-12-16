import Formal.SHIGURE.Part4.Ariadne.RestrictBack
import Formal.SHIGURE.Part4.Ariadne.RigidComparison

/-! # From repairs directly to the Chapter 8 completion groupoid

## Implementation notes

The ambient completion groupoid allows comparisons that need not
respect the projection. Identify the precise subset of its arrows,
using only verticality. The fixed identification forces the fixed
vertex conditions even when no retained edges meet a vertex.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


open ConstrainedChanges

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (h : L.P.Fixed H)

/-- The completion of a repair is constructed from its actual operations. -/
def completeRepair : Repair H L S ⥤ DiagramCompletion L.P.index (L.P.fixedDiagram H h) :=
  rigidFunctor H L S ⋙ Rigid.completionFunctor H L S h

/-- No comparison components are changed by the Chapter 8 presentation. -/
theorem completeRepair_app {A B : Repair H L S} (f : A ⟶ B) (x : V) :
    ((completeRepair H L S h).map f).fst.iso.hom.app (Shape.vertex K x) =
      arrow (f.app x) := rfl

/-- Recover an original reidentification just from a vertical completion arrow. -/
def repairOfComparison {A B : Repair H L S}
    (f : (completeRepair H L S h).obj A ⟶ (completeRepair H L S h).obj B)
    (v : ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))) :
    A ⟶ B :=
  let g := (Rigid.completionHomEquiv A.rigid B.rigid h ⟨f, v⟩).reident
  { app := g.app, fixed := g.fixed, square := g.square }

/-- Every completion arrow with vertical components comes from a unique
reidentification of the actual repairs. -/
def completeRepairHomEquiv (A B : Repair H L S) :
    (A ⟶ B) ≃ {f : (completeRepair H L S h).obj A ⟶ (completeRepair H L S h).obj B //
      ∀ x, p.map (f.fst.iso.hom.app (Shape.vertex K x)) = 𝟙 (p.obj (X x))} where
  toFun f := ⟨(completeRepair H L S h).map f, fun x => map_arrow (f.app x)⟩
  invFun f := repairOfComparison H L S h f.val f.property
  left_inv _ := Reident.ext fun _ => arrow_injective rfl
  right_inv _ := Subtype.ext (CategoryTheory.Limits.CategoricalPullback.hom_ext
    (Core.hom_ext (Shape.natTrans_ext fun _ => rfl)) (Subsingleton.elim _ _))

/-- In particular the functor to the ambient completion groupoid is faithful. -/
theorem completeRepair_faithful : (completeRepair H L S h).Faithful where
  map_injective {A B} _ _ e := (completeRepairHomEquiv H L S h A B).injective (Subtype.ext e)

end SHIGURE.Ariadne
