import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAbsoluteBasis
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomial
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree

/-! # The absolute map in the transitivity computation

First calculation of Proposition 13.7(4). The polynomial vertices
of the transitivity triangle in Appendix C.1 give the two modules.
The structure map is the one induced by the original equations.
-/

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

/-- Generator calculation for Proposition 13.7(4). The prescribed structural
image of each parameter determines both terms by the Leibniz rule. -/
theorem parameter_forms (n : ℕ) :
    formMap (dy n) = dc n - (2 : A) • dc (n+1) := by
  rw [formMap,dy_apply,mapBaseChange_tmul,one_smul,map_D,parameter,two_mul,
    map_sub,map_add,dc_apply,dc_apply,two_smul]

/-- Main basis comparison in Proposition 13.7(4). The polynomial
presentations give free bases, so the column calculation determines
the whole map with its positive sign. -/
theorem forms_b :
    dc.repr.toLinearMap.comp formMap = (b A).comp dy.repr.toLinearMap := by
  apply dy.ext
  intro n
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    Module.Basis.repr_self,parameter_forms,map_sub,map_smul,Module.Basis.repr_self,
    Module.Basis.repr_self]
  exact (relation A n).symm

end SHIGURE.Universal
