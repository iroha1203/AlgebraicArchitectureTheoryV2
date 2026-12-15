import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsModel

/-! # The classical target under extension of scalars (Theorem 12.9) -/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory HomologicalComplex DerivedTensor DerivedTensor.FlatChange

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (I J : Ideal R)

/-- The classical intersection after extension, still in homological degrees. -/
def targetIso :
    ((extend R S).mapHomologicalComplex _).obj
        ((ChainComplex.single₀ _).obj (factor (I ⊔ J))) ≅
      (ChainComplex.single₀ _).obj (factor (imageIdeal S I ⊔ imageIdeal S J)) :=
  (singleMapHomologicalComplex (extend R S) (ComplexShape.down ℕ) 0).app _ ≪≫
    (ChainComplex.single₀ _).mapIso (sumIso S I J)

/-- At zero the target comparison is the quotient map on representatives. -/
theorem targetIso_zero : (targetIso S I J).hom.f 0 = (sumIso S I J).hom := by
  change ((singleMapHomologicalComplex (extend R S) (ComplexShape.down ℕ) 0).hom.app
    (factor (I ⊔ J))).f 0 ≫ ((ChainComplex.single₀ _).map (sumIso S I J).hom).f 0 = _
  rw [singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀_map_f_zero]
  change ((extend R S).map (𝟙 _) ≫ 𝟙 _) ≫ _ = _
  simp

/-- Extend the given augmentation termwise, before changing resolutions. -/
def extendedAugment : extendedChains S I J ⟶
    ((extend R S).mapHomologicalComplex _).obj
      ((ChainComplex.single₀ _).obj (factor (I ⊔ J))) :=
  ((extend R S).mapHomologicalComplex _).map (augment (resolution (factor I)) (ordinary I J))

/-- The classical target in the cohomological grading. -/
def targetCochainIso :
    (((extend R S).mapHomologicalComplex _).obj
      ((ChainComplex.single₀ _).obj (factor (I ⊔ J)))).extend ComplexShape.embeddingDownNat ≅
    (single _ (ComplexShape.up ℤ) 0).obj (factor (imageIdeal S I ⊔ imageIdeal S J)) :=
  (ComplexShape.embeddingDownNat.extendFunctor _).mapIso (targetIso S I J) ≪≫
    classicalIso (imageIdeal S I) (imageIdeal S J)

end SHIGURE.LawIntersection
