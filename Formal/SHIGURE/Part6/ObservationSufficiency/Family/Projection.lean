import Formal.SHIGURE.Part6.ObservationSufficiency.Family.TwoFiber
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Vertical

/-! # The strict and two-fibers of the Grothendieck projection

## Implementation notes

Construction 20.5 marks a solution by an isomorphism in the input category.
The comparison `pushIso` goes in the direction of that mark. Using it in the
categorical pullback produces the quasi-inverse on objects and the natural
comparison needed on arrows. This argument also works with a base containing
noninvertible coefficient changes, since only the marked arrow is inverted.
-/

universe b h v u

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
  SHIGURE.ConstrainedChanges

variable {U : Type b} [Category.{h} U]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u}) (a : U)

/-- Construction 20.5, normalize a marked solution by transporting it along its
chosen mark. Its new projection is the specified input by definition. -/
def normalize (x : EndpointFiber (Grothendieck.forget F) a) :
    (Grothendieck.forget F).Fiber a :=
  ⟨push x.fst x.iso.hom, rfl⟩

variable [∀ a : U, IsGroupoid (F.obj ⟨a⟩)]

/-- The isomorphism above the mark commutes with the endpoint identifications.
This is the component of the comparison for the round trip through the strict fiber. -/
def normalizeIso (x : EndpointFiber (Grothendieck.forget F) a) :
    x ≅ (strictToTwo (Grothendieck.forget F) a).obj (normalize F a x) :=
  CategoricalPullback.mkIso (pushIso x.fst x.iso) (eqToIso (Subsingleton.elim _ _)) (by
    change x.iso.hom ≫ 𝟙 a = x.iso.hom ≫ 𝟙 a
    rfl)

/-- Construction 20.5, equivalence of the actual two-fiber and strict fiber.
Its inverse inserts the identity mark, and its functor conjugates by the
displayed comparisons, retaining all automorphisms. -/
def twoFiberEquivalence :
    EndpointFiber (Grothendieck.forget F) a ≌ (Grothendieck.forget F).Fiber a :=
  (transportEquivalence _ (strictToTwoFullyFaithful (Grothendieck.forget F) a)
    (normalize F a) (normalizeIso F a)).symm

/-- On objects the comparison in Construction 20.5 really pushes along
the given input mark, even in the presence of nontrivial automorphisms. -/
theorem twoFiberEquivalence_obj (x : EndpointFiber (Grothendieck.forget F) a) :
    ((twoFiberEquivalence F a).functor.obj x).val = push x.fst x.iso.hom := rfl

/-- On arrows the comparison in Construction 20.5 is uniquely specified by
the natural square joining the two input transports. -/
theorem twoFiberEquivalence_map {x y : EndpointFiber (Grothendieck.forget F) a}
    (f : x ⟶ y) :
    pushHom x.fst x.iso.hom ≫ ((twoFiberEquivalence F a).functor.map f).val =
      f.fst ≫ pushHom y.fst y.iso.hom := by
  have t := (twoFiberEquivalence F a).unitIso.hom.naturality f
  exact (congrArg (fun k => k.fst) t).symm

/-- Reading through the strict-fiber identification gives the original
category of solutions. The inverse sends a solution to its identity mark. -/
def originalFiberEquivalence :
    EndpointFiber (Grothendieck.forget F) a ≌ F.obj ⟨a⟩ :=
  (twoFiberEquivalence F a).trans (verticalEquivalence F a).symm

end SHIGURE.SolutionFamily
