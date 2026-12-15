import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtQuotient
import Formal.SHIGURE.Part4.HomologicalFoundations.SquarePoint

/-!
# The specified residual as a class of the full Hom complex (C.1 and 12.2)

Use the standard presentation to define the Ext class, then recover it
from any other presentation. For a square-zero coefficient extension,
vanishing detects an actual lift at the original algebra point.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Algebra Conormal SquareZero
universe u
variable {k R B : Type u} [CommRing k] [CommRing R] [CommRing B]
    [Algebra k R] [Algebra k B] (A : CommAlgCat.{u} k) {ι : Type u}
    (x : A →ₐ[k] R) (π : B →ₐ[k] R) (hp : Function.Surjective π)

/-- The coefficient module of the obstruction at the chosen point. -/
abbrev coefficients (x : A →ₐ[k] R) (π : B →ₐ[k] R) (hp : Function.Surjective π) :=
  letI := x.toAlgebra
  ModuleCat.of A (Extension.ofSurjective π hp).Cotangent

/-- The specified class in Ext¹ from the full normalized cotangent complex. -/
def specifiedExt : extGroup A (coefficients A x π hp) 1 := by
  letI := x.toAlgebra
  exact standardExtOne A (coefficients A x π hp) (atPoint (generators A 0) x π hp)

/-- The same Ext class results from every polynomial presentation. -/
theorem specifiedExt_eq (S : Generators k A ι) :
    letI := x.toAlgebra
    specifiedExt A x π hp = toExtOne A (coefficients A x π hp) S (atPoint S x π hp) := by
  letI := x.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq' x.comp_algebraMap.symm
  exact congrArg (standardExtOne A (coefficients A x π hp))
    (specified_natural (generators A 0) S (Extension.ofSurjective π hp)).symm

/-- The full Ext obstruction vanishes exactly when the given point lifts. -/
theorem specifiedExt_zero_iff (h : RingHom.ker π ^ 2 = ⊥) :
    specifiedExt A x π hp = 0 ↔ ∃ g : A →ₐ[k] B, π.comp g = x := by
  letI := x.toAlgebra
  unfold specifiedExt
  rw [map_eq_zero_iff _ (standardExtOne A (coefficients A x π hp)).injective]
  exact atPoint_zero_iff _ _ _ _ h

end SHIGURE.Cotangent
