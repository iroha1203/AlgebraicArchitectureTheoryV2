import Formal.SHIGURE.Part2.Schemes.RelativeSpecBaseChange

/-! # Affine schemes and their direct-image algebras

The representing equivalence of Lemma B.7 reconstructs morphisms and
isomorphisms of affine schemes over an arbitrary base from their actual
structure-sheaf algebras. Algebra arrows have the opposite variance to
scheme arrows.

## Implementation notes

We use the existing relative spectrum and its affine recovery isomorphism.
The normalization of its representing equivalence identifies the resulting
algebra maps with pullback of functions on every open of the base.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace QuasiCoherentAlgebra

variable {X Y : Scheme.{u}} (C : QuasiCoherentAlgebra X)

/-- The direct-image form of the B.7 representing equivalence, before adjunction. -/
def homEquivSheafAlgebraMaps {g : Y ⟶ X} :
    (Over.mk g ⟶ Over.mk C.projection) ≃ (C.algebraSheaf ⟶ directImageStructure g) :=
  C.homEquivDirectImage.trans C.directImageMapsEquivSheaves

/-- Adjunction normalization used to identify the relative-spectrum identity on chart functions. -/
private theorem globalHom_toSpec (S : Scheme.{u}) :
    specGlobalHom S.toSpecΓ = 𝟙 Γ(S, ⊤) := by
  apply (specGlobalHom (X := S) (B := Γ(S, ⊤))).symm.injective
  rw [Equiv.symm_apply_apply]
  change S.toSpecΓ = (ΓSpec.adjunction.homEquiv S (op Γ(S, ⊤))) (𝟙 Γ(S, ⊤)).op
  rw [Adjunction.homEquiv_apply]
  change S.toSpecΓ = ΓSpec.adjunction.unit.app S ≫ Scheme.Spec.map (𝟙 (op Γ(S, ⊤)))
  rw [show Scheme.Spec.map (𝟙 (op Γ(S, ⊤))) = 𝟙 _ from Scheme.Spec.map_id _]
  exact (Category.comp_id (ΓSpec.adjunction.unit.app S)).symm

/-- The identity restricts to the canonical affine comparison, with its original chart included. -/
private theorem restrictMap_id (U : X.AffineZariskiSite) :
    C.restrictMap (𝟙 (Over.mk C.projection)) U =
      (testChartOpenIso C.projection U).hom ≫
        (U.2.preimage C.projection).isoSpec.hom ≫ (C.chartSpectrumIso U).inv := by
  rw [← cancel_mono (C.chart U), C.restrictMap_chart,
    Category.assoc, Category.assoc, ← C.chartSpectrumIso_fromSpec U,
    Iso.inv_hom_id_assoc, IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec,
    testChartOpenIso_hom_ι]
  rfl

/-- On the affine site, the identity has the inverse of the algebra recovery comparison. -/
private theorem homEquivDirectImage_id :
    (C.homEquivDirectImage (𝟙 (Over.mk C.projection))).val = C.sectionsIsoDirectImage.inv := by
  ext1
  funext U
  change specGlobalHom (C.restrictMap (𝟙 (Over.mk C.projection)) U.unop) ≫
    (testChartSectionsIso C.projection U.unop).inv = C.sectionsIsoDirectImage.inv.app U
  rw [C.restrictMap_id]
  rw [show (C.chartSpectrumIso U.unop).inv =
    Spec.map (Spec.preimage (C.chartSpectrumIso U.unop).inv) from (Spec.map_preimage _).symm,
    specGlobalHom_precomp, specGlobalHom_postcomp]
  have norm : specGlobalHom (U.unop.2.preimage C.projection).isoSpec.hom =
      (C.projection ⁻¹ᵁ U.unop.1).topIso.inv := by
    change specGlobalHom ((C.projection ⁻¹ᵁ U.unop.1).toScheme.toSpecΓ ≫
      Spec.map (C.projection ⁻¹ᵁ U.unop.1).topIso.inv) = _
    rw [specGlobalHom_postcomp, globalHom_toSpec, Category.comp_id]
  rw [norm]
  simp only [Category.assoc]
  change Spec.preimage (C.chartSpectrumIso U.unop).inv ≫
    (C.projection ⁻¹ᵁ U.unop.1).topIso.inv ≫
      (testChartOpenIso C.projection U.unop).hom.appTop ≫
        (testChartSectionsIso C.projection U.unop).inv = _
  rw [← Category.assoc ((C.projection ⁻¹ᵁ U.unop.1).topIso.inv)
    ((testChartOpenIso C.projection U.unop).hom.appTop)]
  change Spec.preimage (C.chartSpectrumIso U.unop).inv ≫
    ((testChartSectionsIso C.projection U.unop).hom ≫
      (testChartSectionsIso C.projection U.unop).inv) = _
  rw [Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The identity map is sent to the identity algebra map; this fixes the B.7 normalization. -/
theorem homEquivSheafAlgebraMaps_id :
    C.homEquivSheafAlgebraMaps (𝟙 (Over.mk C.projection)) = 𝟙 C.algebraSheaf := by
  let E := Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := CommRingCat.{u})
  let F := Functor.FullyFaithful.under X.sheaf E.inverse E.fullyFaithfulInverse
  apply F.map_injective
  change F.homEquiv (F.homEquiv.symm (C.affineAlgebraSheafIso.hom ≫
    C.directImageMapsEquivAffineSheaf (C.homEquivDirectImage (𝟙 (Over.mk C.projection))))) =
      (Under.post E.inverse).map (𝟙 C.algebraSheaf)
  rw [Equiv.apply_symm_apply, (Under.post E.inverse).map_id]
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  change C.sectionsIsoDirectImage.hom ≫
      (C.homEquivDirectImage (𝟙 (Over.mk C.projection))).val = 𝟙 _
  rw [C.homEquivDirectImage_id, Iso.hom_inv_id]

/-- B.7 sends any map into the relative spectrum to its actual pullback of functions. -/
theorem homEquivSheafAlgebraMaps_eq {g : Y ⟶ X}
    (h : Over.mk g ⟶ Over.mk C.projection) :
    C.homEquivSheafAlgebraMaps h = directImageStructureMap h := by
  have h' := C.homEquivSheaves_precomp h (𝟙 (Over.mk C.projection))
  rw [Category.comp_id] at h'
  change C.homEquivSheafAlgebraMaps h = _ at h'
  rw [show (C.homEquivDirectImage.trans C.directImageMapsEquivSheaves)
      (𝟙 (Over.mk C.projection)) = 𝟙 C.algebraSheaf from C.homEquivSheafAlgebraMaps_id,
    Category.id_comp] at h'
  exact h'

end QuasiCoherentAlgebra

/-- Pullback of functions along the identity is the identity algebra map. -/
theorem directImageStructureMap_id {X Y : Scheme.{u}} (f : Y ⟶ X) :
    directImageStructureMap (𝟙 (Over.mk f)) = 𝟙 (directImageStructure f) := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext U
  change (𝟙 Y : Y ⟶ Y).appLE _ _ _ = 𝟙 _
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
  exact Y.presheaf.map_id _

/-- Pullback of functions reverses composition of maps over the base. -/
theorem directImageStructureMap_comp {X Y Z W : Scheme.{u}}
    {f : Y ⟶ X} {g : Z ⟶ X} {h : W ⟶ X}
    (a : Over.mk f ⟶ Over.mk g) (b : Over.mk g ⟶ Over.mk h) :
    directImageStructureMap (a ≫ b) = directImageStructureMap b ≫ directImageStructureMap a := by
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  ext1
  funext U
  change (a.left ≫ b.left).appLE _ _ _ = b.left.appLE _ _ _ ≫ a.left.appLE _ _ _
  rw [Scheme.Hom.appLE_comp_appLE]

/-- An isomorphism over the base gives the opposite isomorphism of direct-image algebras. -/
@[simps]
def directImageStructureIso {X Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X}
    (e : Over.mk f ≅ Over.mk g) : directImageStructure g ≅ directImageStructure f where
  hom := directImageStructureMap e.hom
  inv := directImageStructureMap e.inv
  hom_inv_id := by rw [← directImageStructureMap_comp, e.inv_hom_id, directImageStructureMap_id]
  inv_hom_id := by rw [← directImageStructureMap_comp, e.hom_inv_id, directImageStructureMap_id]

namespace QuasiCoherentAlgebra

variable {X Y : Scheme.{u}}

/-- Affine recovery is an isomorphism in the actual category of schemes over the base. -/
def recoverAffineOverIso (f : Y ⟶ X) [IsAffineHom f] :
    Over.mk (ofAffine f).projection ≅ Over.mk f :=
  Over.isoMk (recoverAffineIso f) (recoverAffine_projection f)

/-- The algebra of the reconstructed affine spectrum is the actual direct-image algebra. -/
def ofAffineAlgebraSheafIso (f : Y ⟶ X) [IsAffineHom f] :
    (ofAffine f).algebraSheaf ≅ directImageStructure f :=
  (directImageStructureIso (recoverAffineOverIso f)).symm

/-- Maps into an affine scheme over any base are maps from its actual direct-image algebra. -/
def affineHomEquiv (f : Y ⟶ X) [IsAffineHom f] {Z : Scheme.{u}} (g : Z ⟶ X) :
    (Over.mk g ⟶ Over.mk f) ≃ (directImageStructure f ⟶ directImageStructure g) :=
  (recoverAffineOverIso f).symm.homToEquiv.trans
    ((ofAffine f).homEquivSheafAlgebraMaps.trans (ofAffineAlgebraSheafIso f).homFromEquiv)

/-- The affine representing equivalence is normalized by actual pullback on all base opens. -/
theorem affineHomEquiv_eq (f : Y ⟶ X) [IsAffineHom f] {Z : Scheme.{u}} {g : Z ⟶ X}
    (h : Over.mk g ⟶ Over.mk f) : affineHomEquiv f g h = directImageStructureMap h := by
  change directImageStructureMap (recoverAffineOverIso f).hom ≫
    (ofAffine f).homEquivSheafAlgebraMaps (h ≫ (recoverAffineOverIso f).inv) = _
  rw [(ofAffine f).homEquivSheafAlgebraMaps_eq, directImageStructureMap_comp,
    ← Category.assoc]
  change ((directImageStructureIso (recoverAffineOverIso f)).hom ≫
    (directImageStructureIso (recoverAffineOverIso f)).inv) ≫ _ = _
  rw [Iso.hom_inv_id, Category.id_comp]

/-- Recover an isomorphism of affine schemes from a direct-image algebra isomorphism.
The two affine hypotheses are the geometric hypotheses; the input is an actual algebra iso. -/
def affineIsoOfAlgebraIso {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [IsAffineHom f] [IsAffineHom g]
    (e : directImageStructure f ≅ directImageStructure g) : Over.mk g ≅ Over.mk f where
  hom := (affineHomEquiv f g).symm e.hom
  inv := (affineHomEquiv g f).symm e.inv
  hom_inv_id := by
    apply (affineHomEquiv g g).injective
    simp only [affineHomEquiv_eq, directImageStructureMap_comp, directImageStructureMap_id]
    rw [← affineHomEquiv_eq, ← affineHomEquiv_eq, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, e.inv_hom_id]
  inv_hom_id := by
    apply (affineHomEquiv f f).injective
    simp only [affineHomEquiv_eq, directImageStructureMap_comp, directImageStructureMap_id]
    rw [← affineHomEquiv_eq, ← affineHomEquiv_eq, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, e.hom_inv_id]

/-- The forward scheme map recovers the supplied algebra map, with opposite variance. -/
theorem affineIsoOfAlgebraIso_hom {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [IsAffineHom f] [IsAffineHom g] (e : directImageStructure f ≅ directImageStructure g) :
    affineHomEquiv f g (affineIsoOfAlgebraIso f g e).hom = e.hom :=
  (affineHomEquiv f g).apply_symm_apply e.hom

/-- The inverse scheme map is generated from the inverse of the same algebra isomorphism. -/
theorem affineIsoOfAlgebraIso_inv {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [IsAffineHom f] [IsAffineHom g] (e : directImageStructure f ≅ directImageStructure g) :
    affineHomEquiv g f (affineIsoOfAlgebraIso f g e).inv = e.inv :=
  (affineHomEquiv g f).apply_symm_apply e.inv

/-- For B.7, identify an affine test scheme with the relative spectrum using its algebra iso. -/
def isoOfAlgebraSheafIso (C : QuasiCoherentAlgebra X) (f : Y ⟶ X) [IsAffineHom f]
    (e : C.algebraSheaf ≅ directImageStructure f) : Over.mk f ≅ Over.mk C.projection :=
  affineIsoOfAlgebraIso C.projection f e

/-- The B.7 coordinate of the isomorphism's forward map is exactly the supplied algebra map. -/
theorem isoOfAlgebraSheafIso_hom (C : QuasiCoherentAlgebra X) (f : Y ⟶ X) [IsAffineHom f]
    (e : C.algebraSheaf ≅ directImageStructure f) :
    C.homEquivSheafAlgebraMaps (C.isoOfAlgebraSheafIso f e).hom = e.hom := by
  rw [C.homEquivSheafAlgebraMaps_eq, ← affineHomEquiv_eq]
  exact affineIsoOfAlgebraIso_hom C.projection f e

/-- The forward scheme map is the inverse B.7 HomEquiv applied to the same algebra map. -/
theorem isoOfAlgebraSheafIso_hom_eq (C : QuasiCoherentAlgebra X) (f : Y ⟶ X) [IsAffineHom f]
    (e : C.algebraSheaf ≅ directImageStructure f) :
    (C.isoOfAlgebraSheafIso f e).hom = C.homEquivSheafAlgebraMaps.symm e.hom := by
  apply C.homEquivSheafAlgebraMaps.injective
  rw [C.isoOfAlgebraSheafIso_hom, Equiv.apply_symm_apply]

/-- The inverse B.7 identification recovers the inverse of the supplied algebra iso. -/
theorem isoOfAlgebraSheafIso_inv (C : QuasiCoherentAlgebra X) (f : Y ⟶ X) [IsAffineHom f]
    (e : C.algebraSheaf ≅ directImageStructure f) :
    affineHomEquiv f C.projection (C.isoOfAlgebraSheafIso f e).inv = e.inv :=
  affineIsoOfAlgebraIso_inv C.projection f e

/-- The affine HomEquiv sends identity scheme maps to identity algebra maps. -/
theorem affineHomEquiv_id (f : Y ⟶ X) [IsAffineHom f] :
    affineHomEquiv f f (𝟙 (Over.mk f)) = 𝟙 (directImageStructure f) := by
  rw [affineHomEquiv_eq, directImageStructureMap_id]

/-- The affine HomEquiv reverses composition, as required by the algebra variance. -/
theorem affineHomEquiv_comp {Z W : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X) (h : W ⟶ X)
    [IsAffineHom f] [IsAffineHom g] (a : Over.mk h ⟶ Over.mk g) (b : Over.mk g ⟶ Over.mk f) :
    affineHomEquiv f h (a ≫ b) = affineHomEquiv f g b ≫ affineHomEquiv g h a := by
  rw [affineHomEquiv_eq, affineHomEquiv_eq, affineHomEquiv_eq, directImageStructureMap_comp]

/-- The reconstructed isomorphism for the identity algebra isomorphism is the identity. -/
theorem affineIsoOfAlgebraIso_refl (f : Y ⟶ X) [IsAffineHom f] :
    affineIsoOfAlgebraIso f f (Iso.refl _) = Iso.refl (Over.mk f) := by
  apply Iso.ext
  apply (affineHomEquiv f f).injective
  simp only [affineIsoOfAlgebraIso_hom, Iso.refl_hom, affineHomEquiv_id]

/-- Composition of algebra isomorphisms gives the reverse composition of scheme isomorphisms. -/
theorem affineIsoOfAlgebraIso_trans {Z W : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ X) (h : W ⟶ X)
    [IsAffineHom f] [IsAffineHom g] [IsAffineHom h]
    (e : directImageStructure f ≅ directImageStructure g)
    (e' : directImageStructure g ≅ directImageStructure h) :
    affineIsoOfAlgebraIso f h (e ≪≫ e') =
      affineIsoOfAlgebraIso g h e' ≪≫ affineIsoOfAlgebraIso f g e := by
  apply Iso.ext
  apply (affineHomEquiv f h).injective
  rw [affineIsoOfAlgebraIso_hom, Iso.trans_hom, Iso.trans_hom,
    affineHomEquiv_comp, affineIsoOfAlgebraIso_hom, affineIsoOfAlgebraIso_hom]

end QuasiCoherentAlgebra

end

end SHIGURE.SchemeDescent
