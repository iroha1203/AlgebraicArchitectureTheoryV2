import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalBasis
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOrigin

/-! # The ambient lift of the specified zero point -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero
variable (a : ℕ → ℤ)

/-- Evaluate coefficients of the presentation at the specified reduced point. -/
scoped instance originAlgebra : Algebra A ℤ := origin.toAlgebra

/-- The extension of the reduced ring with the prescribed parameter values. -/
abbrev E := Extension.ofSurjective (reduce a) (onto a)

/-- The square of the kernel in this presentation vanishes. -/
theorem square : (E a).ker ^ 2 = ⊥ := square_zero a

/-- The ambient lift has zero change variables and the specified parameters. -/
def ambient : G.toExtension.Hom (E a) := by
  let g : P →ₐ[S] Thick a := aeval (fun _ => 0)
  refine ⟨g.toRingHom,g.commutes,fun z => ?_⟩
  have h : (reduce a).comp g = origin.comp (Ideal.Quotient.mkₐ S I) := by
    apply MvPolynomial.algHom_ext
    intro n
    rw [AlgHom.comp_apply,AlgHom.comp_apply]
    change reduce a (aeval (fun _ : ℕ => (0 : Thick a)) (X n)) = origin (c n)
    rw [aeval_X,map_zero,origin_c]
  exact (DFunLike.congr_fun h z).trans (congrArg origin (scalar z).symm)

/-- The signed equation at the ambient lift is the prescribed multiple of epsilon. -/
theorem residual (n : ℕ) :
    includeCoeff (square a) (Extension.Cotangent.map (ambient a) (classAt n)) =
      infinitesimal a (a n) := by
  rw [classAt_eq,residual_mk]
  change aeval (fun _ : ℕ => (0 : Thick a)) (f n) = _
  rw [f_eq,map_add,map_sub,map_mul,map_ofNat,aeval_X,aeval_X,aeval_C,variable_value,
    mul_zero,sub_zero,add_zero]

end SHIGURE.Universal
