import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsSingle
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsZero

/-!
# The classical comparison after flat extension (Theorem 12.9)

The target is supported in degree zero. The square on zero-chains
therefore proves the equality of the two maps of complexes.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory HomologicalComplex DerivedTensor DerivedTensor.FlatChange

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- Before regrading, flat change intertwines the augmentations. -/
theorem chainChange_augment :
    extendedAugment S I J ≫ (targetIso S I J).hom =
      chainChange S I J ≫ augment (resolution (factor (imageIdeal S I)))
        (ordinary (imageIdeal S I) (imageIdeal S J)) := by
  apply to_single_hom_ext
  rw [comp_f, comp_f, targetIso_zero]
  exact chainChange_zero S I J

/-- In cohomological degrees the termwise scalar extension of the
augmentation agrees with the classical comparison for the image ideals. -/
theorem derivedChange_comparison :
    extendMap (extendedAugment S I J) ComplexShape.embeddingDownNat ≫
        (targetCochainIso S I J).hom =
      derivedChange S I J ≫ comparison (imageIdeal S I) (imageIdeal S J) := by
  change _ ≫ extendMap (targetIso S I J).hom ComplexShape.embeddingDownNat ≫
    (classicalIso _ _).hom = extendMap (chainChange S I J) _ ≫
      extendMap (augment _ _) _ ≫ (classicalIso _ _).hom
  rw [← Category.assoc, ← extendMap_comp, chainChange_augment, extendMap_comp, Category.assoc]

/-- On H⁰ this same map gives the classical comparison of (12.4). -/
theorem derivedChange_zero :
    homologyMap (derivedChange S I J) 0 ≫ (zero (imageIdeal S I) (imageIdeal S J)).hom =
      homologyMap (extendMap (extendedAugment S I J) ComplexShape.embeddingDownNat) 0 ≫
        homologyMap (targetCochainIso S I J).hom 0 ≫
          (singleObjHomologySelfIso (ComplexShape.up ℤ) 0
            (factor (imageIdeal S I ⊔ imageIdeal S J))).hom := by
  change _ ≫ homologyMap (comparison _ _) 0 ≫ _ = _
  rw [← Category.assoc, ← homologyMap_comp, ← derivedChange_comparison, homologyMap_comp,
    Category.assoc]

end SHIGURE.LawIntersection
