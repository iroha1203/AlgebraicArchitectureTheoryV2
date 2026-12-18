import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawFunctional
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # The relation-free chart of Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open Algebra Conormal
open scoped Polynomial
variable (k : Type u) [Field k]

/-- Use a single generator for the affine line. The coordinate map
is already an isomorphism. -/
def free : Generators k k[X] Unit :=
  Generators.ofAlgHom (MvPolynomial.pUnitAlgEquiv k).toAlgHom
    (MvPolynomial.pUnitAlgEquiv k).surjective

/-- There are no nonzero relations on the new coordinate. -/
theorem free_kernel : (free k).toExtension.ker = ⊥ := by
  refine (Generators.ker_ofAlgHom (MvPolynomial.pUnitAlgEquiv k).toAlgHom
    (MvPolynomial.pUnitAlgEquiv k).surjective).trans ?_
  exact (RingHom.injective_iff_ker_eq_bot _).mp (MvPolynomial.pUnitAlgEquiv k).injective

/-- The conormal module vanishes before specialization at the origin. -/
theorem free_conormal : Subsingleton (free k).toExtension.Cotangent := by
  haveI : Subsingleton (free k).toExtension.ker := by
    rw [free_kernel]
    infer_instance
  exact Extension.Cotangent.mk_surjective.subsingleton

/-- At the new origin there is no first obstruction space left. -/
theorem free_zero :
    letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
    Subsingleton (Obstruction (free k).toExtension k) := by
  letI := (Polynomial.aeval (R := k) (0 : k)).toAlgebra
  letI := free_conormal k
  apply Submodule.Quotient.subsingleton_iff.mpr
  exact Subsingleton.elim _ _

end SHIGURE.AxisLaw
