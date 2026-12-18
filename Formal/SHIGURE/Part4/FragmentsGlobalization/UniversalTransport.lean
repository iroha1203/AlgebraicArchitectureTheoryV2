import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAugmentation
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomCocycle
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicExtension

/-! # Transport of the actual extension functional through the signed complex

Proposition 13.7(4). The functional on the free relation module is the one defining
the primitive extension. Its transport must keep every input value.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Resolution

open CochainComplex HomComplex

/-- The same functional as in the morphism of short exact sequences. -/
def functional (a : ℕ → ℤ) : complex.X (-1) ⟶ ModuleCat.of ℤ ℤ :=
  (SingleCone.minusOne resolution.f).inv ≫ ModuleCat.ofHom (Extension.evaluate a)

/-- Pulling back the functional does not negate the residual. -/
theorem precompose (a : ℕ → ℤ) :
    iso.hom.f (-1) ≫ functional a =
      (relationsIso ℤ).hom ≫ ModuleCat.ofHom (Extension.evaluate a) := by
  change ((relationsIso ℤ).hom ≫ (SingleCone.minusOne resolution.f).hom) ≫ _ = _
  simp only [functional,Category.assoc,Iso.hom_inv_id_assoc]

/-- The representative in the Hom complex of the resolution. -/
def cocycle (a : ℕ → ℤ) : Cochain complex
    ((singleFunctor _ 0).obj (ModuleCat.of ℤ ℤ)) 1 :=
  Cochain.toSingleMk (functional a) (by decide)

/-- Equality of the cochains themselves, before taking cohomology. -/
theorem unchanged (a : ℕ → ℤ) :
    (Cochain.ofHom iso.hom).comp (cocycle a) (zero_add 1) = ProductHom.cochain ℤ a := by
  rw [cocycle,← Cochain.toSingleMk_precomp,precompose]
  rfl

end Resolution

end SHIGURE.Universal
