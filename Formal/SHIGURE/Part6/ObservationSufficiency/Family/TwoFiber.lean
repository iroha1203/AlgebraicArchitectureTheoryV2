import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # Vertical arrows and marked inputs

## Implementation notes

Construction 20.5 uses two genuinely different fibers. The strict fiber is mathlib's
`Functor.Fiber`, retaining only arrows above the identity, and the two-fiber is
Construction 8.8's `EndpointFiber`, a categorical pullback with the terminal groupoid.
An equality of objects gives a canonical mark via `eqToIso`. This avoids a choice of
base automorphism and lets us recover vertical arrows by the marked square.
-/

universe u v w z

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable {X : Type u} {U : Type w} [Category.{v} X] [Category.{z} U] (p : X ⥤ U) (a : U)

/-- Construction 20.5, inclusion with the identity mark on every strictly fixed input. -/
@[simps! obj_fst obj_iso_hom map_fst]
def strictToTwo : p.Fiber a ⥤ EndpointFiber p a where
  obj x := endpointFiberObj p a x.val (eqToIso x.property)
  map {x y} f := endpointFiberHom p a f.val (by
    haveI := f.property
    simpa using (IsHomLift.commSq p (𝟙 a) f.val).w)
  map_id x := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp f g := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- Construction 20.5, the marked square for two identity marks is precisely the
condition of lying over the identity, including for nontrivial automorphism groups. -/
def strictToTwoFullyFaithful : (strictToTwo p a).FullyFaithful where
  preimage {x y} f := ⟨f.fst,
    IsHomLift.of_commsq p (𝟙 a) f.fst x.property y.property (by
      simpa using endpointFiber_hom_condition p a f)⟩
  map_preimage f := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  preimage_map f := rfl

/-- A strict fiber in Construction 20.5 retains the groupoid structure of its
ambient solutions, via the fully faithful comparison to the marked fiber. -/
theorem strictFiber_isGroupoid [IsGroupoid X] : IsGroupoid (p.Fiber a) where
  all_isIso f := (strictToTwoFullyFaithful p a).isIso_of_isIso_map f

end SHIGURE.SolutionFamily
