import Formal.SHIGURE.Part4.Ariadne.RigidObjects
import Formal.SHIGURE.Part4.Ariadne.RigidGroupoid
import Formal.SHIGURE.Part4.Ariadne.RigidForward
import Formal.SHIGURE.Part4.Ariadne.RepairInverse

/-! # Reading all vertex components of a diagram comparison in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}


variable {A B : Rigid H L S}

/-- Read the vertical components of the strict isomorphism on the original vertices. -/
def RigidIso.vertex (f : A ⟶ B) (x : V) : Vertical p (X x) :=
  ⟨f.iso.app (Shape.vertex K x), Aut.ext (f.vertical x)⟩

/-- The recovered component keeps the whole arrow. -/
theorem RigidIso.arrow_vertex (f : A ⟶ B) (x : V) :
    arrow (f.vertex x) = f.iso.hom.app (Shape.vertex K x) := rfl

/-- A strict comparison is determined by its components in the ambient category. -/
theorem RigidIso.ext_app {f g : A ⟶ B} (h : ∀ x : V,
    f.iso.hom.app (Shape.vertex K x) = g.iso.hom.app (Shape.vertex K x)) : f = g :=
  RigidIso.ext (Iso.ext (Shape.natTrans_ext h))

/-- Every vertical isomorphism compatible with the fixed vertices gives a
reidentification, by naturality on each edge of the actual diagram. -/
def RigidIso.reident (f : A ⟶ B) : A.repair ⟶ B.repair where
  app := f.vertex
  fixed x hx := arrow_injective (f.fixed x hx)
  square e := by
    have k := f.iso.hom.naturality (Shape.edge K e)
    rw [A.toCoreDiagram.diagram_edge, B.toCoreDiagram.diagram_edge] at k
    exact k

/-- Recovering the reidentification keeps all components. -/
theorem RigidIso.reident_app (f : A ⟶ B) (x : V) :
    arrow (f.reident.app x) = f.iso.hom.app (Shape.vertex K x) := rfl

/-- A bijection of the complete hom sets for the given diagrams. -/
def rigidHomEquiv (A B : Rigid H L S) : (A ⟶ B) ≃ (A.repair ⟶ B.repair) where
  toFun := RigidIso.reident
  invFun := Rigid.ofReident
  left_inv _ := RigidIso.ext_app fun _ => rfl
  right_inv _ := Reident.ext fun _ => arrow_injective rfl

end SHIGURE.Ariadne
