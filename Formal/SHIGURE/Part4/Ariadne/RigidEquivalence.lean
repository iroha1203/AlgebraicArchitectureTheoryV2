import Formal.SHIGURE.Part4.Ariadne.RigidBack

/-! # Equivalence with strict diagram completions in Proposition 11.5a

## Implementation notes

Extracting the lifts of the edge arrows can change their presentation.
Construct the forward map from the operation squares, which are
independent of the choice of the proof of uniqueness. In both
compositions, equality transport has identity components.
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


/-- Send each reidentification to a natural isomorphism without changing its components. -/
def Reident.rigid {A B : Repair H L S} (f : A ⟶ B) : A.rigid ⟶ B.rigid :=
  Rigid.ofReident (A := A.rigid) (B := B.rigid) ⟨f.app, f.fixed, f.square⟩

/-- Each vertex of the natural isomorphism displays the actual reidentification. -/
theorem Reident.rigid_app {A B : Repair H L S} (f : A ⟶ B) (x : V) :
    f.rigid.iso.hom.app (Shape.vertex K x) = arrow (f.app x) := rfl

/-- Equality transport of a diagram does not change any vertex component. -/
theorem RigidIso.eqToHom_app {A B : Rigid H L S} (e : A = B) (x : V) :
    (RigidIso.iso (eqToHom e)).hom.app (Shape.vertex K x) = 𝟙 (X x) := by
  cases e
  rfl

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Represent a repair as an actual diagram, retaining the given comparisons. -/
def rigidFunctor : Repair H L S ⥤ Rigid H L S where
  obj := Repair.rigid
  map := Reident.rigid
  map_id _ := RigidIso.ext_app fun _ => rfl
  map_comp _ _ := RigidIso.ext_app fun _ => rfl

/-- Use strong lifting to recover the actual operations and read the vertex components. -/
def extractFunctor : Rigid H L S ⥤ Repair H L S where
  obj := Rigid.repair
  map := RigidIso.reident
  map_id _ := Reident.ext fun _ => arrow_injective rfl
  map_comp _ _ := Reident.ext fun _ => arrow_injective rfl

/-- The two constructions recover every lift and reidentification. -/
theorem rigid_extract_id : rigidFunctor H L S ⋙ extractFunctor H L S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => (rigidEquiv H L S).left_inv A) ?_
  intro A B f
  apply Reident.ext
  intro x
  rw [Reident.comp_app, Reident.comp_app, Reident.eqToHom_app, Reident.eqToHom_app,
    one_mul, mul_one]
  exact arrow_injective rfl

/-- Recovery is strict also on diagrams and all their comparisons. -/
theorem extract_rigid_id : extractFunctor H L S ⋙ rigidFunctor H L S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun A => (rigidEquiv H L S).right_inv A) ?_
  intro A B f
  apply RigidIso.ext_app
  intro x
  rw [RigidIso.comp_iso, RigidIso.comp_iso, Iso.trans_hom, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.comp_app, RigidIso.eqToHom_app, RigidIso.eqToHom_app]
  let g : X x ⟶ X x := f.iso.hom.app (Shape.vertex K x)
  exact ((Category.id_comp (g ≫ 𝟙 _)).trans (Category.comp_id g)).symm

/-- Proposition 11.5a for the strict presentation on the prescribed vertex objects. -/
def rigidEquivalence : Repair H L S ≌ Rigid H L S :=
  CategoryTheory.Equivalence.mk (rigidFunctor H L S) (extractFunctor H L S)
    (eqToIso (rigid_extract_id H L S).symm) (eqToIso (extract_rigid_id H L S))

end SHIGURE.Ariadne
