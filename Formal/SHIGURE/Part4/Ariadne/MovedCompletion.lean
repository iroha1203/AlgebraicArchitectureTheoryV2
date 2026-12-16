import Formal.SHIGURE.Part4.Ariadne.MovedRecovery
import Formal.SHIGURE.Part4.Ariadne.MovedConjugation
import Formal.SHIGURE.Part4.Ariadne.RestrictCompletion

/-! # General identifications and the completion condition (8.2) in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Moved
open ConstrainedChanges CategoryTheory.Functor CategoryTheory.Limits

/-- The inverse of the restricted diagram change, followed by the strict identification. -/
def identification (A : Moved H L S) (h : L.P.Fixed H) :
    L.P.index ⋙ A.shownDiagram.diagram ≅ L.P.fixedDiagram H h :=
  isoWhiskerLeft L.P.index A.changeIso.symm ≪≫ A.original.rigid.identification h

/-- The fixed component is the inverse of the recorded vertex change. -/
theorem identification_app (A : Moved H L S) (h : L.P.Fixed H) (x : L.P.Point) :
    (A.identification h).hom.app (Shape.vertex L.P.skeleton x) = (A.theta x.val).val.inv := by
  change (A.theta x.val).val.inv ≫
    (A.original.rigid.identification h).hom.app (Shape.vertex L.P.skeleton x) = _
  rw [Rigid.identification_app, Category.comp_id]

/-- Reading the new diagram with its transported identification gives a Chapter 8 completion. -/
def completion (A : Moved H L S) (h : L.P.Fixed H) :
    DiagramCompletion L.P.index (L.P.fixedDiagram H h) :=
  diagramCompletionObj _ _ A.shownDiagram.diagram (A.identification h)

/-- The displayed comparison commutes with the two fixed identifications. -/
theorem fixed_square {A B : Moved H L S} (h : L.P.Fixed H) (f : A ⟶ B) :
    isoWhiskerLeft L.P.index f.gamma ≪≫ B.identification h = A.identification h := by
  apply Iso.ext
  apply Shape.natTrans_ext
  intro x
  change f.gamma.hom.app (Shape.vertex K x.val) ≫
    (B.identification h).hom.app (Shape.vertex L.P.skeleton x) =
      (A.identification h).hom.app (Shape.vertex L.P.skeleton x)
  rw [identification_app, identification_app]
  have e := f.beta_app x.val
  rw [f.beta.fixed x.val x.mem] at e
  exact ((Iso.inv_comp_eq (A.theta x.val).val).mpr e).symm.trans (Category.comp_id _)

/-- The functor to the general completions of Chapter 8 uses the displayed comparison. -/
def completionFunctor (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (h : L.P.Fixed H) :
    Moved H L S ⥤ DiagramCompletion L.P.index (L.P.fixedDiagram H h) where
  obj A := A.completion h
  map f := endpointFiberHom (diagramRestriction L.P.index) (Core.mk (L.P.fixedDiagram H h))
    ⟨f.gamma⟩ (Core.hom_ext (congrArg Iso.hom (fixed_square h f)))
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

end Moved
end SHIGURE.Ariadne
