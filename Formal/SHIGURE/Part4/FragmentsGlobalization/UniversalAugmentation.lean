import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalResolution

/-! # Generator signs and the specified map to the cokernel

Proposition 13.7(4). The prescribed cokernel identification determines which free
generators must be negated in the chain comparison.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory Dyadic
namespace Resolution

/-- Read the augmentation after the signed chain isomorphism. -/
def augment : (K ℤ).X 0 ⟶ ModuleCat.of ℤ (Alternating.away 2) :=
  iso.hom.f 0 ≫ (SingleCone.zero resolution.f).inv ≫ resolution.g

/-- Each change generator goes to the negative reciprocal power. -/
theorem augment_e (n : ℕ) :
    augment ((changesIso ℤ).inv (e ℤ n)) = -(Alternating.reciprocal 2 ^ n) := by
  change fraction ((SingleCone.zero resolution.f).inv
    (iso.hom.f 0 ((changesIso ℤ).inv (e ℤ n)))) = _
  rw [change_map,map_neg,fraction_e]

end Resolution

end SHIGURE.Universal
