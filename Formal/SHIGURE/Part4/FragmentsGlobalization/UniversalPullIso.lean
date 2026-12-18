import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTwoTerms

/-! # Scalar extension of the whole projective representative

Proposition 13.7(4). The square and the two support bounds extend the prescribed
identifications to all degrees, with no flatness assumption.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic
open scoped TensorProduct
namespace Pull
variable {R T : Type u} [CommRing R] [CommRing T] (g : R →+* T)

attribute [local instance] additive

/-- The comparison is an actual chain isomorphism of the extended model. -/
def iso : model g ≅ K T :=
  TwoTerms.iso (X := model g) (Y := K T) (source g) (target g)
    (fun i h k => (ModuleCat.extendScalars g).map_isZero (K_zero R i h k))
    (K_zero T) (commutes g)

/-- The degree minus one component of the comparison in Proposition 13.7(4)
uses the same coefficient map on the relation generators. -/
theorem iso_hom_f_minus_one : (iso g).hom.f (-1) = (source g).hom := rfl

/-- The degree zero component uses the original change generators
after extension of scalars. -/
theorem iso_hom_f_zero : (iso g).hom.f 0 = (target g).hom := rfl

end Pull

end SHIGURE.Universal
