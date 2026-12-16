import Formal.SHIGURE.Part4.Ariadne.RigidEquivalence

/-! # Actual components of the strict equivalence of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Applying the equivalence and reading back the whole repair is the identity. -/
theorem rigid_forward_inverse :
    (rigidEquivalence H L S).functor ⋙ (rigidEquivalence H L S).inverse = 𝟭 _ :=
  rigid_extract_id H L S

/-- No natural isomorphism or operation is lost on the diagram side. -/
theorem rigid_inverse_forward :
    (rigidEquivalence H L S).inverse ⋙ (rigidEquivalence H L S).functor = 𝟭 _ :=
  extract_rigid_id H L S

/-- The image diagram evaluates a generator by the actual operation. -/
theorem rigid_edge (A : Repair H L S) (e : Edge V) :
    ((rigidEquivalence H L S).functor.obj A).diagram.map (Shape.edge K e) = A.op e :=
  A.rigid.toCoreDiagram.diagram_edge e

/-- Each natural isomorphism displays the actual reidentification at every vertex. -/
theorem rigid_app {A B : Repair H L S} (f : A ⟶ B) (x : V) :
    ((rigidEquivalence H L S).functor.map f).iso.hom.app (Shape.vertex K x) =
      arrow (f.app x) := f.rigid_app x

/-- The inverse functor uses the actual edge of the given diagram. -/
theorem rigid_inverse_edge (A : Rigid H L S) (e : Edge V) :
    ((rigidEquivalence H L S).inverse.obj A).op e = A.diagram.map (Shape.edge K e) :=
  (A.toCoreDiagram.diagram_edge e).symm

/-- The inverse carries each vertex label over unchanged. -/
theorem rigid_inverse_app {A B : Rigid H L S} (f : A ⟶ B) (x : V) :
    arrow (((rigidEquivalence H L S).inverse.map f).app x) =
      f.iso.hom.app (Shape.vertex K x) := f.reident_app x

/-- Reading the lift of an image diagram recovers precisely the original one. -/
theorem rigid_lift (A : Repair H L S) :
    ((rigidEquivalence H L S).inverse.obj ((rigidEquivalence H L S).functor.obj A)).lift =
      A.lift :=
  congrArg Repair.lift ((rigidEquiv H L S).left_inv A)

end SHIGURE.Ariadne
