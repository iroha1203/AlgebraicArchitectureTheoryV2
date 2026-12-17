import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairInverse

/-! # The product isomorphism and all hom sets in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- The category used for the free coordinate is a groupoid.
There is one arrow for every ordered pair of middle labels. -/
def pairGroupoid (M : Type t) : Groupoid.{0} (Codiscrete M) :=
  Groupoid.ofHomUnique (fun {_ _} => (inferInstance : Unique Unit))

/-- The strict laws give an isomorphism in the category of categories. -/
def pairIso :
    Cat.of (Repair (F.frame H) (layout e L) (scope e L h S)) ≅
      Cat.of (Repair H L S × Codiscrete F.Mid) where
  hom := (F.pairForward L h S H).toCatHom
  inv := (F.pairBackward L h S H).toCatHom
  hom_inv_id := congrArg CategoryTheory.Functor.toCatHom (F.forward_backward L h S H)
  inv_hom_id := congrArg CategoryTheory.Functor.toCatHom (F.backward_forward L h S H)

/-- Every old arrow lifts uniquely between any two specified expansions.
The second component of a morphism in the product is unique. -/
def oldHom (A B : Repair (F.frame H) (layout e L) (scope e L h S)) :
    (A ⟶ B) ≃ ((F.repairPair L h S H A).1 ⟶ (F.repairPair L h S H B).1) :=
  ((F.pairEquivalence L h S H).fullyFaithfulFunctor.homEquiv).trans
    { toFun := fun f => f.1
      invFun := fun g => (g, ⟨⟩)
      left_inv := fun _ => CategoryTheory.Prod.hom_ext rfl (@Subsingleton.elim Unit _ _ _)
      right_inv := fun _ => rfl }

/-- The map on hom sets is the restriction of actual automorphisms. -/
theorem oldHom_app {A B : Repair (F.frame H) (layout e L) (scope e L h S)}
    (f : A ⟶ B) (x : V) :
    (F.oldHom L h S H A B f).app x = f.app (Node.old x) := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
