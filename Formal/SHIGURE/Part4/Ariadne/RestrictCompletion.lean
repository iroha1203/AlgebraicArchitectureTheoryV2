import Formal.SHIGURE.Part4.Ariadne.RestrictStrict
import Formal.SHIGURE.Part4.Ariadne.ShapeNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase

/-! # The strict identification as a Chapter 8 diagram completion -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


namespace Rigid
open ConstrainedChanges CategoryTheory.Limits CategoryTheory.Functor

/-- The underlying completion, including the identification on the entire diagram. -/
def completion (A : Rigid H L S) (h : L.P.Fixed H) :
    DiagramCompletion L.P.index (L.P.fixedDiagram H h) :=
  diagramCompletionObj _ _ A.diagram (A.identification h)

/-- The fixed identification is preserved at every arrow, as in (8.2). -/
theorem fixed_square {A B : Rigid H L S} (h : L.P.Fixed H) (f : A ⟶ B) :
    isoWhiskerLeft L.P.index f.iso ≪≫ B.identification h = A.identification h := by
  apply Iso.ext
  apply Shape.natTrans_ext
  intro x
  change f.iso.hom.app (Shape.vertex K x.val) ≫
      (B.identification h).hom.app (Shape.vertex L.P.skeleton x) =
    (A.identification h).hom.app (Shape.vertex L.P.skeleton x)
  rw [A.identification_app, B.identification_app, f.fixed _ x.mem]
  exact Category.id_comp (𝟙 (X x.val))

/-- Compare completions using exactly the natural isomorphism of the strict diagrams. -/
def completionMap {A B : Rigid H L S} (h : L.P.Fixed H) (f : A ⟶ B) :
    A.completion h ⟶ B.completion h :=
  endpointFiberHom (diagramRestriction L.P.index) (Core.mk (L.P.fixedDiagram H h))
    ⟨f.iso⟩ (Core.hom_ext (congrArg Iso.hom (fixed_square h f)))

/-- Map the strict presentation into the independent diagram-completion groupoid. -/
def completionFunctor (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (h : L.P.Fixed H) :
    Rigid H L S ⥤ DiagramCompletion L.P.index (L.P.fixedDiagram H h) where
  obj A := A.completion h
  map := completionMap h
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The functor keeps the actual comparison of diagrams. -/
theorem completionFunctor_iso {A B : Rigid H L S} (h : L.P.Fixed H) (f : A ⟶ B) :
    ((completionFunctor H L S h).map f).fst.iso = f.iso := rfl

end Rigid
end SHIGURE.Ariadne
