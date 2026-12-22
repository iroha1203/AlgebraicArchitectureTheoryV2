import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainModelPullback

/-! # Assembly and flat coefficient comparisons with Laws in Theorem 22.2a(1)

## Implementation notes

The equations and inclusions of Setting 10.1 select full subcategories.
Transporting just the proof of the Laws along an equality of base maps
retains the original objects and morphisms of the ambient category.
Transporting the entire functor would obscure the strict commutation
with assembly. The two diagrams can thus be tested on the underlying
domain presentations by faithfulness of the inclusion.
-/

noncomputable section
universe u w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory RealizationFamilies
open SHIGURE.TensorDomains (expanded)

variable {X Y Z : Scheme.{u}} {k : Type u} [CommRing k] {σ : Signature.{u}} {I : Type w}
  (P : AffineLawPresentation k (expanded σ)) (L : I → DomainLaws.Clause σ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- Reindex the Laws of a realization along an equality of structure
maps, retaining the entire domain presentation of Setting 10.1. -/
def realizationRebase {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c) :
    Realizations P L a ⥤ Realizations P L c where
  obj M := ⟨M.obj, h ▸ M.property⟩
  map m := ObjectProperty.homMk m.hom
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- The underlying map in `realizationRebase` is the original comparison
of all carriers and domains, including for noninvertible arrows. -/
theorem realization_rebase_map_hom {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c)
    {M N : Realizations P L a} (m : M ⟶ N) :
    ((realizationRebase P L h).map m).hom = m.hom := rfl

/-- Reindexing the tables and their realizations commutes strictly with
`modelAssembly` on objects and morphisms for both families of Laws. -/
theorem model_assembly_rebase {a c : X ⟶ Spec (CommRingCat.of k)} (h : a = c) :
    modelRebase P L h ⋙ modelAssembly P L c =
      modelAssembly P L a ⋙ realizationRebase P L h := rfl

/-- Restrict the identity constraint of Setting 10.1 to the realizations
of the prescribed Laws after removing the identity on the base. -/
def realizationUnit :
    realizationPullback P L b (𝟙 X) ⋙ realizationRebase P L (Category.id_comp b) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ ((nativeUnit X σ).app M.obj))
    (fun m => ObjectProperty.hom_ext _ ((nativeUnit X σ).hom.naturality m.hom))

/-- The identity component of `realizationUnit` acts by the original
unit on the expanded signature of Setting 10.1. -/
theorem realization_unit_hom (M : Realizations P L b) :
    ((realizationUnit P L b).hom.app M).hom = (nativeUnit X σ).hom.app M.obj := rfl

/-- Restrict the comparison of two flat pullbacks to realizations after
identifying the two composites of their coefficient maps. -/
def realizationComp (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] :
    realizationPullback P L b g ⋙ realizationPullback P L (g ≫ b) f ⋙
      realizationRebase P L (Category.assoc f g b).symm ≅ realizationPullback P L b (f ≫ g) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ ((nativeComp σ f g).app M.obj))
    (fun m => ObjectProperty.hom_ext _ ((nativeComp σ f g).hom.naturality m.hom))

/-- The component of `realizationComp` on a realization uses the same
two-stage comparison as its underlying presentation in Setting 10.1. -/
theorem realization_comp_hom (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g]
    (M : Realizations P L b) :
    ((realizationComp P L b f g).hom.app M).hom = (nativeComp σ f g).hom.app M.obj := rfl

/-- The unit diagram of Theorem 22.2a(1) commutes for every table
satisfying the equations and inclusion Laws over the given base. -/
theorem model_comparison_unit (A : Models P L b) :
    (modelAssembly P L b).mapIso ((modelUnit P L b).app A) =
      (realizationRebase P L (Category.id_comp b)).mapIso
        ((modelComparison P L b (𝟙 X)).app A) ≪≫
      (realizationUnit P L b).app ((modelAssembly P L b).obj A) := by
  apply Iso.ext
  exact ObjectProperty.hom_ext _ (congrArg Iso.hom (comparison_unit A.obj))

/-- The composition diagram of Theorem 22.2a(1) commutes for any two
flat scheme maps, with both paths compared over the same coefficient map. -/
theorem model_comparison_comp (f : Z ⟶ Y) (g : Y ⟶ X) [Flat f] [Flat g] (A : Models P L b) :
    (modelAssembly P L ((f ≫ g) ≫ b)).mapIso ((modelComp P L b f g).app A) ≪≫
        (modelComparison P L b (f ≫ g)).app A =
      (realizationRebase P L (Category.assoc f g b).symm).mapIso
        ((modelComparison P L (g ≫ b) f).app ((modelPullback P L b g).obj A) ≪≫
          (realizationPullback P L (g ≫ b) f).mapIso ((modelComparison P L b g).app A)) ≪≫
      (realizationComp P L b f g).app ((modelAssembly P L b).obj A) := by
  apply Iso.ext
  exact ObjectProperty.hom_ext _ (congrArg Iso.hom (comparison_comp f g A.obj))

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
