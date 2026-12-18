import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHigh
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomial
import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # The polynomial vertices for the actual universal parameter map -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory Transitivity KaehlerDifferential

/-- The parameters form the first polynomial algebra. -/
abbrev params := CommAlgCat.of ℤ S

/-- The quotient, considered as an absolute algebra. -/
abbrev absolute := CommAlgCat.of ℤ A

/-- The original relative structure map, now a map over the integers. -/
def structureMap : params →ₐ[ℤ] absolute := (algebraMap S A).toIntAlgHom

/-- Countably many polynomial parameters yield a projective module
of absolute Kähler differentials. -/
theorem parameters_projective : Projective (ModuleCat.of S Ω[S⁄ℤ]) :=
  ModuleCat.projective_of_free (mvPolynomialBasis ℤ ℕ)

/-- At the left vertex the derived extension has only degree zero. -/
theorem base_zero (i : ℤ) (hi : i ≠ 0) :
    IsZero ((derivedBaseChange (B := params) (A := absolute) structureMap).homology i) :=
  lower (B := params) (U := absolute) structureMap (AlgEquiv.refl : S ≃ₐ[ℤ] S) parameters_projective i hi

/-- The middle vertex vanishes off degree zero by elimination of parameters. -/
theorem absolute_zero (i : ℤ) (hi : i ≠ 0) :
    IsZero ((Cotangent.cochain absolute).homology i) :=
  middle (U := absolute) polynomial i hi

/-- The actual relative cotangent complex has no cohomology below degree minus one. -/
theorem relative_zero (i : ℤ) (hi : i ≤ -2) :
    IsZero ((Cotangent.cochain (CommAlgCat.of S A)).homology i) :=
  by
    have e : overBase (B := params) (A := absolute) structureMap = CommAlgCat.of S A := by
      have h : structureMap.toAlgebra = (inferInstance : Algebra S A) := by
        exact Algebra.algebra_ext _ _ fun _ => rfl
      exact congrArg (fun a : Algebra S A => @CommAlgCat.of S _ A _ a) h
    rw [← e]
    exact high (B := params) (U := absolute) structureMap (AlgEquiv.refl : S ≃ₐ[ℤ] S)
      parameters_projective polynomial i hi

end SHIGURE.Universal
