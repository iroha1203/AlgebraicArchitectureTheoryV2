import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionGain
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionCoker

/-!
# The intersection increment as a Tor cokernel (Appendix C.8, Proposition C.10)

Implementation notes. Restrict the scalars of the tensor kernel to R when
comparing it with mathlib Tor in the category of R-modules. The connecting
formula identifies the image of each representative in the common ambient
tensor product, independently of quotient choices.
-/

noncomputable section
namespace SHIGURE.Intersection
open CategoryTheory MonoidalCategory SHIGURE.DerivedTensor
open scoped TensorProduct
universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S] (U V : Submodule R M)

/-- The coefficient pair of C.10 after applying Tor₁(S,-) and taking
the cokernel of its second arrow. -/
abbrev TorQuot := Coker (ModuleCat.of R S) (pair U V)

/-- C.10, the intersection increment is the cokernel of the arrow
induced by the difference of the two quotient maps. -/
def intersectionTor : Gain S U V ≃ₗ[R] TorQuot S U V :=
  ((gainEquiv S U V).restrictScalars R).trans
    (cokerEquiv (ModuleCat.of R S) (pair_shortExact U V)).symm

/-- C.10, the comparison sends a Tor representative to the unique
increment class with this common residue. -/
theorem intersectionTor_symm_mk (z : tor (ModuleCat.of R S) (pair U V).X₃ 1) :
    (gainEquiv S U V ((intersectionTor S U V).symm (Submodule.Quotient.mk z))).val =
      (connecting (ModuleCat.of R S) (pair_shortExact U V)).hom z := by
  let e := cokerEquiv (ModuleCat.of R S) (pair_shortExact U V)
  let y := e (Submodule.Quotient.mk z)
  change (gainEquiv S U V ((gainEquiv S U V).symm y)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end SHIGURE.Intersection
