import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomCocycle
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFunctionals
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOriginPull

/-! # Derived Hom at the actual origin of the universal family

Proposition 13.7(4). Use the module structure from the origin and the actual residual
of Theorem 12.2 to identify the cochains before and after pullback.

## Implementation notes

Use the same basis coordinates as in Pull.identify_apply. Thus the
comparison through D is the identity on sequences, including the actual
residual of the ambient lift. This retains information that passing to
the abstract isomorphism of Ext groups would discard.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits Dyadic CochainComplex HomComplex
namespace ProductHom

open Algebra

/-- Both models have identical coordinates over the point. -/
def comparison : model A ≅ model ℤ := iso A ≪≫ (iso ℤ).symm

/-- The actual residual transported to the free generators. -/
def representative (a : ℕ → ℤ) :=
  cochain A (values a conormalBasis (Extension.Cotangent.map (ambient a)))

/-- The comparison sends the residual itself to the original cochain. -/
theorem comparison_apply (a : ℕ → ℤ) :
    comparison.hom.f 1 (representative a) = cochain ℤ a := by
  rw [representative,values_residual]
  change (iso ℤ).inv.f 1 ((iso A).hom.f 1 (closed A a).val) = _
  rw [mapped,← mapped ℤ,← ModuleCat.comp_apply,← HomologicalComplex.comp_f]
  rw [Iso.hom_inv_id]
  rfl

end ProductHom

end SHIGURE.Universal
