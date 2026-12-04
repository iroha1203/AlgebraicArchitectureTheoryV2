import Formal.SHIGURE.Part3.SemanticChanges.TotalEndpointIsomorphisms
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! # Independent endpoint comparisons through the canonical Cartesian lift

The existing fibered-category construction supplies the inverse to a
Cartesian lift over a base isomorphism. Composing this lift with the original
fiber isomorphism avoids a second proof of pseudofunctor coherence.
-/
universe u v w z
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory
variable {J : Type u} [Category.{v} J] (F : TheorySemantics.{u,v,w,z} J)

/-- The canonical Cartesian lift of an independently chosen base isomorphism is invertible. -/
def totalCartesianIso {a b : J} (e : a ≅ b) (y : F.obj ⟨Opposite.op b⟩) :
    Pseudofunctor.CoGrothendieck.domainCartesianLift y e.hom ≅
      (⟨b, y⟩ : TotalCategory F) := by
  letI := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift y e.hom
  letI : IsIso (Pseudofunctor.CoGrothendieck.cartesianLift y e.hom) :=
    Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget F) e.hom
      (Pseudofunctor.CoGrothendieck.cartesianLift y e.hom)
  exact asIso (Pseudofunctor.CoGrothendieck.cartesianLift y e.hom)

/-- The canonical lift isomorphism retains its original Cartesian lift as the whole hom. -/
@[simp] theorem totalCartesianIso_hom {a b : J} (e : a ≅ b) (y : F.obj ⟨Opposite.op b⟩) :
    (totalCartesianIso F e y).hom = Pseudofunctor.CoGrothendieck.cartesianLift y e.hom := rfl

/-- Projecting the canonical lift recovers the whole independent base isomorphism. -/
@[simp] theorem totalCartesianIso_baseIso {a b : J} (e : a ≅ b) (y : F.obj ⟨Opposite.op b⟩) :
    (Pseudofunctor.CoGrothendieck.forget F).mapIso (totalCartesianIso F e y) = e := by
  apply Iso.ext
  rfl

/-- The inverse lift has exactly the independently supplied inverse base arrow. -/
@[simp] theorem totalCartesianIso_inv_base {a b : J} (e : a ≅ b) (y : F.obj ⟨Opposite.op b⟩) :
    (totalCartesianIso F e y).inv.base = e.inv :=
  congrArg Iso.inv (totalCartesianIso_baseIso F e y)

namespace TotalEndpointIso
variable {F} {X Y : TotalCategory F}

/-- Assemble the comparison using the original fiber isomorphism and canonical Cartesian lift. -/
private def assembledIso (e : TotalEndpointIso F X Y) : X ≅ Y :=
  (Pseudofunctor.CoGrothendieck.ι F X.base).mapIso e.stateIso ≪≫
    totalCartesianIso F e.theoryIso Y.fiber

/-- The assembled isomorphism has exactly the independently specified total arrow. -/
private theorem assembledIso_hom (e : TotalEndpointIso F X Y) : (assembledIso e).hom = e.toHom := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [assembledIso, toHom, totalCartesianIso])
  simp [assembledIso, toHom, totalCartesianIso,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι,
    F.mapComp_id_right_inv_app, CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom, ← CategoryTheory.Cat.Hom₂.comp_app]

/-- The actual total isomorphism has the original theory and state hom, with its inverse derived. -/
def toIso (e : TotalEndpointIso F X Y) : X ≅ Y where
  hom := e.toHom
  inv := (assembledIso e).inv
  hom_inv_id := by
    rw [← assembledIso_hom]
    exact (assembledIso e).hom_inv_id
  inv_hom_id := by
    rw [← assembledIso_hom]
    exact (assembledIso e).inv_hom_id

/-- Constructing a total isomorphism retains the entire independently supplied arrow. -/
@[simp] theorem toIso_hom (e : TotalEndpointIso F X Y) : e.toIso.hom = e.toHom := rfl

/-- The theory hom is exactly the originally supplied base isomorphism's hom. -/
@[simp] theorem toIso_hom_base (e : TotalEndpointIso F X Y) :
    e.toIso.hom.base = e.theoryIso.hom := rfl

/-- The state hom is exactly the original fiber isomorphism's hom, without dependent casts. -/
@[simp] theorem toIso_hom_state (e : TotalEndpointIso F X Y) :
    totalState F e.toIso.hom = e.stateIso.hom := rfl

/-- The inverse is the canonical inverse lift followed by the original inverse fiber comparison. -/
theorem toIso_inv (e : TotalEndpointIso F X Y) :
    e.toIso.inv = (totalCartesianIso F e.theoryIso Y.fiber).inv ≫
      (Pseudofunctor.CoGrothendieck.ι F X.base).map e.stateIso.inv := rfl

/-- Projection recovers both hom and inverse of the original whole theory isomorphism. -/
@[simp] theorem toIso_baseIso (e : TotalEndpointIso F X Y) :
    (Pseudofunctor.CoGrothendieck.forget F).mapIso e.toIso = e.theoryIso := by
  apply Iso.ext
  rfl

/-- The actual inverse total arrow retains the original inverse theory comparison. -/
@[simp] theorem toIso_inv_base (e : TotalEndpointIso F X Y) :
    e.toIso.inv.base = e.theoryIso.inv := congrArg Iso.inv e.toIso_baseIso

end TotalEndpointIso
end SHIGURE.SemanticChanges
