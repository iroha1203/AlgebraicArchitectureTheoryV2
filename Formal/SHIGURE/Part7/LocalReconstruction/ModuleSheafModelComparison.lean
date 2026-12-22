import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorCoherence

/-! # Assembly and the pullback constraints of scheme realizations (Theorem 22.2a)

## Implementation notes

Assembly first identifies the two constraints on quasi-coherent structures
by full faithfulness. The rank and Law conditions then select full
subcategories over the specified base maps. The identity and associativity
laws of the base category give equalities of these maps. We compare the
two transports by a natural isomorphism so that both paths in each diagram
live in the same realization category. A comparison on carriers alone
would omit this change of base map.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {X Y Z : Scheme.{u}} {σ : Signature.{u}}

/-- The assembly API for the unit in Theorem 22.2a uses the actual
quasi-coherent structure comparison on every tensor table. -/
theorem assembly_unit (A : TensorTables X σ) :
    (assembly X σ).map (unit A).hom =
      (comparison (𝟙 X) A).hom ≫ (schemeStructurePullbackId X).hom.app A.assemble :=
  (fullyFaithful X σ).map_preimage (X := (pullback (𝟙 X)).obj A) (Y := A) _

/-- The assembly API for two arbitrary scheme maps identifies the two
paths through the comparison of quasi-coherent structures. -/
theorem assembly_composite (f : Z ⟶ Y) (g : Y ⟶ X) (A : TensorTables X σ) :
    (assembly Z σ).map (composite f g A).hom ≫ (comparison (f ≫ g) A).hom =
      ((comparison f ((pullback g).obj A)).hom ≫
        (schemeStructurePullbackFunctor f).map (comparison g A).hom) ≫
        (schemeStructurePullbackComp g f).hom.app A.assemble := by
  apply (Iso.eq_comp_inv _).mp
  simp only [Category.assoc]
  exact (fullyFaithful Z σ).map_preimage
    (X := (pullback f).obj ((pullback g).obj A)) (Y := (pullback (f ≫ g)).obj A) _

variable {k : Type u} [CommRing k] (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- Assembly commutes with the equality transport used in Definition 6.1.
The underlying table and all its arrows are unchanged at reflexivity. -/
def modelRebaseComparison {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c) :
    modelRebase P n h ⋙ modelAssembly P n c ≅
      modelAssembly P n a ⋙ (schemeRealizationBaseMapCongr P n h).functor := by
  subst c
  exact Iso.refl _

/-- The base comparison remains invisible after postcomposition with
any underlying structure map out of the given realization. -/
theorem model_rebase_comparison_map {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c)
    (A : Models P n a) {M : SchemeRealization P n a} (m : (modelAssembly P n a).obj A ⟶ M)
    {K : SchemeTensorStructure X σ} (g : M.obj ⟶ K) :
    ((modelRebaseComparison P n h).hom.app A).hom ≫
      ((schemeRealizationBaseMapCongr P n h).functor.map m).hom ≫
      (schemeRealizationBaseMapCongrForgetIso P n h).hom.app M ≫ g = m.hom ≫ g := by
  subst c
  change 𝟙 _ ≫ m.hom ≫ 𝟙 _ ≫ g = _
  simp only [Category.id_comp]

/-- Theorem 22.2a, unit diagram. For every model of the prescribed Laws
and ranks, assembly takes the table unit to the realization unit via
the pullback comparison and the identity transport of the base map. -/
theorem model_comparison_unit (A : Models P n b) :
    (modelAssembly P n b).mapIso ((modelUnit P n b).app A) =
      (modelRebaseComparison P n (Category.id_comp b)).app
        ((modelPullback P n b (𝟙 X)).obj A) ≪≫
      (schemeRealizationBaseMapCongr P n (Category.id_comp b)).functor.mapIso
        ((modelComparison P n b (𝟙 X)).app A) ≪≫
      (schemeRealizationPullbackId P n b).app ((modelAssembly P n b).obj A) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  refine (congrArg (fun m => m.hom) (assembly_unit A.obj)).trans ?_
  exact (model_rebase_comparison_map P n (Category.id_comp b)
    ((modelPullback P n b (𝟙 X)).obj A)
    (M := (schemeRealizationPullback P n b (𝟙 X)).obj ((modelAssembly P n b).obj A))
    ((modelComparison P n b (𝟙 X)).hom.app A)
    ((schemeStructurePullbackId X).hom.app A.obj.assemble).hom).symm

/-- Theorem 22.2a, composition diagram. Comparing after direct pullback
agrees with comparing at both stages and using the realization constraint.
Both scheme maps are arbitrary. -/
theorem model_comparison_comp (f : Z ⟶ Y) (g : Y ⟶ X) (A : Models P n b) :
    (modelAssembly P n ((f ≫ g) ≫ b)).mapIso ((modelComp P n b f g).app A) ≪≫
        (modelComparison P n b (f ≫ g)).app A =
      (modelRebaseComparison P n (Category.assoc f g b).symm).app
        ((modelPullback P n (g ≫ b) f).obj ((modelPullback P n b g).obj A)) ≪≫
      (schemeRealizationBaseMapCongr P n (Category.assoc f g b).symm).functor.mapIso
        ((modelComparison P n (g ≫ b) f).app ((modelPullback P n b g).obj A) ≪≫
          (schemeRealizationPullback P n (g ≫ b) f).mapIso ((modelComparison P n b g).app A)) ≪≫
      (schemeRealizationPullbackComp P n b g f).app ((modelAssembly P n b).obj A) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  refine (congrArg (fun m => m.hom) (assembly_composite f g A.obj)).trans ?_
  exact (model_rebase_comparison_map P n (Category.assoc f g b).symm
    ((modelPullback P n (g ≫ b) f).obj ((modelPullback P n b g).obj A))
    (M := (schemeRealizationPullback P n (g ≫ b) f).obj
      ((schemeRealizationPullback P n b g).obj ((modelAssembly P n b).obj A)))
    ((modelComparison P n (g ≫ b) f).hom.app ((modelPullback P n b g).obj A) ≫
      (schemeRealizationPullback P n (g ≫ b) f).map ((modelComparison P n b g).hom.app A))
    ((schemeStructurePullbackComp g f).hom.app A.obj.assemble).hom).symm

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
