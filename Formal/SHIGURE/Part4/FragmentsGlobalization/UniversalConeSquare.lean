import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConeMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDegrees
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFormMap

/-! # The two signed basis identifications in the cone

Compatibility calculation for Proposition 13.7(4). Use the
absolute terms of Appendix C.1 for the actual polynomial family and
compare them with the bases from the signed presentation.

## Implementation notes

The signed equation represents the positive parameter in degree
minus one. Its relative differential is negative, so the changes in
degree zero must be negated when passing to the cone. The other
simultaneous choice of signs would reverse the residual cochain.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic KaehlerDifferential
open scoped TensorProduct

/-- The natural absolute differential of the structural map. -/
abbrev absoluteMap :
    ModuleCat.of A (A ⊗[S] Ω[S⁄ℤ]) ⟶ ModuleCat.of A Ω[A⁄ℤ] :=
  ModuleCat.ofHom formMap

/-- Keep the sign of the equation variable in the left term. -/
def sourceIso : ModuleCat.of A (F A) ≅ ModuleCat.of A (A ⊗[S] Ω[S⁄ℤ]) :=
  dy.repr.symm.toModuleIso

/-- Negate the change variable in the right term. -/
def targetIso : ModuleCat.of A (F A) ≅ ModuleCat.of A Ω[A⁄ℤ] :=
  -dc.repr.symm.toModuleIso

/-- The signs carry the negative presentation differential to the
positive differential on the two absolute terms. -/
theorem form_square :
    sourceIso.hom ≫ absoluteMap = ModuleCat.ofHom (-b A) ≫ targetIso.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change formMap (dy.repr.symm x) = -dc.repr.symm (-b A x)
  rw [map_neg,neg_neg]
  apply dc.repr.injective
  have h := DFunLike.congr_fun forms_b (dy.repr.symm x)
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at h
  rw [h,LinearEquiv.apply_symm_apply]

end SHIGURE.Universal
