import Formal.SHIGURE.Part4.Ariadne.RigidObjects
import Formal.SHIGURE.Part4.Ariadne.ShapeNaturality

/-! # Extending reidentifications to diagrams in Proposition 11.5a

## Implementation notes

We use the vertical automorphisms themselves as the components of the
natural isomorphism. Checking the edge squares alone would leave the
comparison loops untreated. Their squares follow from centralization
in Setting 11.1, and the presentation then gives naturality on all arrows.
-/

noncomputable section
namespace SHIGURE.Ariadne.Rigid
open CategoryTheory
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {C : Type i} [Category.{j} C] {D : Type m} [Category.{n} D]
  {p : E ⥤ C} {q : C ⥤ D} {X : V → E} {K : Cells V}
  {R : Selection p q X} {L : Layout K} {S : Set L.Candidate} {H : Frame K R}

variable {A B : Rigid H L S} (f : Reident A.repair B.repair)

/-- Naturality for `ofReident` follows from the squares of Definition 11.4
and the action of the projection kernel on each specified comparison. -/
private theorem reident_naturality :
    ∀ (x y : V) (g : Shape.vertex K x ⟶ Shape.vertex K y),
      A.diagram.map g ≫ arrow (f.app y) = arrow (f.app x) ≫ B.diagram.map g := by
  refine (Shape.naturality_iff A.diagram B.diagram (fun x => arrow (f.app x))).mpr ⟨?_, ?_⟩
  · intro x y e
    change A.diagram.map (Shape.edge K ⟨x, y, e⟩) ≫ arrow (f.app y) =
      arrow (f.app x) ≫ B.diagram.map (Shape.edge K ⟨x, y, e⟩)
    rw [A.toCoreDiagram.diagram_edge, B.toCoreDiagram.diagram_edge]
    exact f.square ⟨x, y, e⟩
  · intro c
    change (A.diagram.mapIso (Shape.comparison K c)).hom ≫ arrow (f.app (K.tgt c)) =
      arrow (f.app (K.tgt c)) ≫ (B.diagram.mapIso (Shape.comparison K c)).hom
    rw [A.toCoreDiagram.diagram_comparison, B.toCoreDiagram.diagram_comparison]
    exact (H.central c ((R.coordinates (K.tgt c)).symm (Additive.ofMul (f.app (K.tgt c))))).symm

/-- In Proposition 11.5a every reidentification of the recovered repairs
induces an isomorphism of diagrams preserving the strict fixed identification. -/
def ofReident : RigidIso A B where
  iso := NatIso.ofComponents (F := A.diagram) (G := B.diagram) (fun x => (f.app x.as).val)
    (fun {x y} g => reident_naturality f x.as y.as g)
  vertical x := map_arrow (f.app x)
  fixed x hx := congrArg (fun a : Vertical p (X x) => arrow a) (f.fixed x hx)

/-- Simplify the component of `ofReident` to the original kernel arrow at
every vertex, including both endpoints of each forbidden edge. -/
@[simp] theorem ofReident_app (x : V) :
    (ofReident f).iso.hom.app (Shape.vertex K x) = arrow (f.app x) := rfl

end SHIGURE.Ariadne.Rigid
