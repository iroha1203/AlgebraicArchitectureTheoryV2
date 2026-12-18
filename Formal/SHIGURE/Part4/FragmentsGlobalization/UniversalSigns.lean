import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFree
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDifferential

/-! # Differential after passing to the chosen bases -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra CategoryTheory CategoryTheory.Limits Dyadic

/-- Keep the original scalar structure from the presentation. -/
local instance actionForms : Module A G.toExtension.CotangentSpace := formModule G

/-- Both bases transport the actual differential to minus the relation map. -/
theorem signed_d :
    G.cotangentSpaceBasis.repr.toLinearMap.comp G.toExtension.cotangentComplex =
      (-b A).comp conormalBasis.repr.toLinearMap := by
  apply conormalBasis.ext
  intro n
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.coe_coe,Module.Basis.repr_self,basis_apply,
    differential,map_add,map_neg,map_add,Module.Basis.repr_self,Module.Basis.repr_self]
  change -e A n + (e A (n+1) + e A (n+1)) = -(b A (e A n))
  rw [relation,neg_sub,two_smul]
  abel

end SHIGURE.Universal
