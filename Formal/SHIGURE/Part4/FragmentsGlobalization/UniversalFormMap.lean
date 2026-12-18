import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAbsoluteBasis
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomial
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree

/-! # The absolute map in the transitivity computation -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra KaehlerDifferential Dyadic
open scoped TensorProduct

/-- The action on differentials along the original structure map. -/
def formMap : A ⊗[S] Ω[S⁄ℤ] →ₗ[A] Ω[A⁄ℤ] := mapBaseChange ℤ S A

/-- First vertex in the dy coordinates. -/
def dy := (mvPolynomialBasis ℤ ℕ).baseChange A

/-- Second vertex in the dc coordinates. -/
def dc := absoluteBasis polynomial

/-- The first basis is given by extension of the original differentials. -/
theorem dy_apply (n : ℕ) : dy n = (1 : A) ⊗ₜ[S] D ℤ S (y n) := by
  rw [dy,Module.Basis.baseChange_apply,mvPolynomialBasis_apply]
  rfl

/-- The second basis consists of the actual change differentials. -/
theorem dc_apply (n : ℕ) : dc n = D ℤ A (c n) := by
  rw [dc,absoluteBasis_apply,polynomial_X]

/-- The differential of the structural image of a parameter. -/
theorem parameter_forms (n : ℕ) :
    formMap (dy n) = dc n - (2 : A) • dc (n+1) := by
  rw [formMap,dy_apply,mapBaseChange_tmul,one_smul,map_D,parameter,two_mul,
    map_sub,map_add,dc_apply,dc_apply,two_smul]

/-- Thus on the absolute side the map is b, with the positive sign. -/
theorem forms_b :
    dc.repr.toLinearMap.comp formMap = (b A).comp dy.repr.toLinearMap := by
  apply dy.ext
  intro n
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    Module.Basis.repr_self,parameter_forms,map_sub,map_smul,Module.Basis.repr_self,
    Module.Basis.repr_self]
  exact (relation A n).symm

end SHIGURE.Universal
