import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOriginPull

/-! # The pullback on the specified generators

Proposition 13.7(4). The generator tests use the integral origin so the two possible
signs remain distinct after the change of coefficients.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Pull

namespace Test

/-- Each extended generator is sent to the corresponding integer basis vector. -/
theorem at_origin (n : ℕ) :
    (identify origin.toRingHom).hom (base origin.toRingHom n) = e ℤ n :=
  identify_apply _ _

/-- No sign has entered the relation generators in the pullback. -/
theorem not_negative :
    (identify origin.toRingHom).hom (base origin.toRingHom 0) ≠ -e ℤ 0 := by
  rw [at_origin]
  intro h
  have a := congrArg (fun u : F ℤ => u 0) h
  simp only [e,Finsupp.neg_apply,Finsupp.single_eq_same] at a
  omega

end Test
end Pull

end SHIGURE.Universal
