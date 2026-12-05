import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialNaturalPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientNaturalEquivalence

/-! # Boundedness of independent polynomial pullback

The coefficient section is transported by the existing symmetric coefficient
pullback isomorphism. Its evaluated natural map is proved equal on every test
scheme to the independent semantic pullback. The established classification
then supplies the original degree bound, without an effectivity premise.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent

variable {X Y : Scheme.{u}}

/-- Convert an actual top section to its original unit-module morphism. -/
private def coefficientSectionHom (M : X.Modules) (c : M.val.obj (op ⊤)) : unitModule X ⟶ M :=
  (M.unitHomEquiv.trans (moduleSectionsTopEquiv M)).symm c

/-- The abstract section equivalence recovers its entire original unit-module morphism. -/
private theorem coefficientSectionHom_section (M : X.Modules) (a : unitModule X ⟶ M) :
    coefficientSectionHom M (moduleSectionsTopEquiv M (M.unitHomEquiv a)) = a :=
  (M.unitHomEquiv.trans (moduleSectionsTopEquiv M)).symm_apply_apply a

/-- Transport a global bounded coefficient section by the existing canonical pullback comparison. -/
def symmetricCoefficientSectionPullback (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    (symmetricCoefficientSheaf ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) d).val.obj (op ⊤) :=
  moduleSectionsTopEquiv _ ((symmetricCoefficientSheaf
    ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) d).unitHomEquiv
      (symmetricCoefficientPointPullback E F hE hF d c f))

/-- The coefficient section retains the entire native pulled-back unit-module morphism. -/
private theorem coefficientSectionHom_pullback (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    coefficientSectionHom _ (symmetricCoefficientSectionPullback f E F hE hF d c) =
      symmetricCoefficientPointPullback E F hE hF d c f := by
  simpa only [symmetricCoefficientSectionPullback] using
    coefficientSectionHom_section
      (symmetricCoefficientSheaf ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) d)
      (symmetricCoefficientPointPullback E F hE hF d c f)

/-- Successive pulls of a native unit-module morphism agree with its composite pull. -/
private theorem coefficientUnitPoint_comp {T : Scheme.{u}} (f : Y ⟶ X) (g : T ⟶ Y)
    (M : X.Modules) (a : unitModule X ⟶ M) :
    (RealizationFamilies.unitModulePullbackIso g).inv ≫
        (Scheme.Modules.pullback g).map
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a) ≫
        (Scheme.Modules.pullbackComp g f).hom.app M =
      (RealizationFamilies.unitModulePullbackIso (g ≫ f)).inv ≫
        (Scheme.Modules.pullback (g ≫ f)).map a := by
  have hu : (RealizationFamilies.unitModulePullbackIso g).inv ≫
      (Scheme.Modules.pullback g).map (RealizationFamilies.unitModulePullbackIso f).inv ≫
      (Scheme.Modules.pullbackComp g f).hom.app (unitModule X) =
        (RealizationFamilies.unitModulePullbackIso (g ≫ f)).inv := by
    apply (cancel_mono (RealizationFamilies.unitModulePullbackIso (g ≫ f)).hom).mp
    simp only [Category.assoc]
    rw [← RealizationFamilies.unitModulePullbackIso_comp f g]
    simp only [Iso.map_inv_hom_id_assoc, Iso.inv_hom_id]
  simp only [Functor.map_comp, Category.assoc]
  have hn := (Scheme.Modules.pullbackComp g f).hom.naturality a
  change (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a) ≫
      (Scheme.Modules.pullbackComp g f).hom.app M =
    (Scheme.Modules.pullbackComp g f).hom.app (unitModule X) ≫
      (Scheme.Modules.pullback (g ≫ f)).map a at hn
  rw [hn]
  simpa only [Category.assoc] using congrArg
    (fun k => k ≫ (Scheme.Modules.pullback (g ≫ f)).map a) hu

/-- The actual coefficient point after base change uses the original input and output comparisons. -/
theorem symmetricCoefficientSectionPullback_point (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤))
    {T : Scheme.{u}} (g : T ⟶ Y) :
    symmetricCoefficientPointPullback ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d
        (symmetricCoefficientSectionPullback f E F hE hF d c) g =
      symmetricCoefficientPointPullback E F hE hF d c (g ≫ f) ≫
        tensorModuleMap ((Scheme.Modules.pullbackComp g f).inv.app F)
          (boundedDualSheafMap ((Scheme.Modules.pullbackComp g f).hom.app E) d) := by
  have hc : (Scheme.Modules.pullback g).map (symmetricCoefficientPullbackIso f E F hE hF d).hom ≫
      (symmetricCoefficientPullbackIso g ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).hom =
    (Scheme.Modules.pullbackComp g f).hom.app (symmetricCoefficientSheaf E F d) ≫
      (symmetricCoefficientPullbackIso (g ≫ f) E F hE hF d).hom ≫
        tensorModuleMap ((Scheme.Modules.pullbackComp g f).inv.app F)
          (boundedDualSheafMap ((Scheme.Modules.pullbackComp g f).hom.app E) d) := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp g f).inv.app
      (symmetricCoefficientSheaf E F d))).mp
    simpa only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] using
      symmetricCoefficientPullbackIso_comp f g E F hE hF d
  change (RealizationFamilies.unitModulePullbackIso g).inv ≫
      (Scheme.Modules.pullback g).map
        (coefficientSectionHom _ (symmetricCoefficientSectionPullback f E F hE hF d c)) ≫
      (symmetricCoefficientPullbackIso g ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).hom = _
  rw [coefficientSectionHom_pullback]
  change (RealizationFamilies.unitModulePullbackIso g).inv ≫
      (Scheme.Modules.pullback g).map
        ((RealizationFamilies.unitModulePullbackIso f).inv ≫
          (Scheme.Modules.pullback f).map (coefficientSectionHom _ c) ≫
            (symmetricCoefficientPullbackIso f E F hE hF d).hom) ≫ _ = _
  simp only [Functor.map_comp, Category.assoc]
  rw [hc]
  simpa only [Functor.map_comp, Category.assoc] using congrArg
    (fun k => k ≫ (symmetricCoefficientPullbackIso (g ≫ f) E F hE hF d).hom ≫
      tensorModuleMap ((Scheme.Modules.pullbackComp g f).inv.app F)
        (boundedDualSheafMap ((Scheme.Modules.pullbackComp g f).hom.app E) d))
    (coefficientUnitPoint_comp f g (symmetricCoefficientSheaf E F d) (coefficientSectionHom _ c))

/-- Transporting the actual coefficient section recovers the independent semantic pullback on all tests. -/
theorem symmetricCoefficientSectionPullback_naturalMap (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (c : (symmetricCoefficientSheaf E F d).val.obj (op ⊤)) :
    symmetricCoefficientSectionNaturalMap ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d
        (symmetricCoefficientSectionPullback f E F hE hF d c) =
      (symmetricCoefficientSectionNaturalMap E F hE hF d c).pullback f := by
  apply SheafNaturalMap.ext
  intro T g x
  change symmetricCoefficientPointPullback ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d
      (symmetricCoefficientSectionPullback f E F hE hF d c) g ≫
      coefficientEvaluationMap _ _ d x =
    (symmetricCoefficientPointPullback E F hE hF d c (g ≫ f) ≫
      coefficientEvaluationMap _ _ d (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E)) ≫
        (Scheme.Modules.pullbackComp g f).inv.app F
  have he := coefficientEvaluationMap_naturality
    (E := (Scheme.Modules.pullback (g ≫ f)).obj E)
    (E' := (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj E))
    (F := (Scheme.Modules.pullback (g ≫ f)).obj F)
    (F' := (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj F))
    ((Scheme.Modules.pullbackComp g f).hom.app E)
    ((Scheme.Modules.pullbackComp g f).inv.app F) d x
  rw [symmetricCoefficientSectionPullback_point]
  simpa only [Category.assoc] using congrArg
    (fun k => symmetricCoefficientPointPullback E F hE hF d c (g ≫ f) ≫ k) he

/-- Every independent bounded polynomial operation retains its degree under arbitrary base change. -/
theorem HasSheafDegreeLE.pullback (f : Y ⟶ X) {E F : X.Modules}
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    {η : SheafNaturalMap E F} (hη : HasSheafDegreeLE E F d η) :
    HasSheafDegreeLE ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) d
      (η.pullback f) := by
  let c := (symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm ⟨η, hη⟩
  have hr : symmetricCoefficientSectionNaturalMap E F hE hF d c = η :=
    congrArg Subtype.val ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).apply_symm_apply ⟨η, hη⟩)
  rw [← hr, ← symmetricCoefficientSectionPullback_naturalMap f E F hE hF d c]
  exact symmetricCoefficientSectionNaturalMap_degreeLE _ _ hE.pullback hF.pullback d _

/-- Generic coefficient recovery commutes with the proved semantic pullback as a whole section. -/
theorem symmetricCoefficientSheafNaturalEquiv_pullback (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (η : SheafNaturalMap E F) (hη : HasSheafDegreeLE E F d η) :
    (symmetricCoefficientSheafNaturalEquiv ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).symm
        ⟨η.pullback f, hη.pullback f hE hF d⟩ =
      symmetricCoefficientSectionPullback f E F hE hF d
        ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm ⟨η, hη⟩) := by
  apply (symmetricCoefficientSheafNaturalEquiv ((Scheme.Modules.pullback f).obj E)
    ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply]
  change η.pullback f =
    symmetricCoefficientSectionNaturalMap ((Scheme.Modules.pullback f).obj E)
      ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d
        (symmetricCoefficientSectionPullback f E F hE hF d
          ((symmetricCoefficientSheafNaturalEquiv E F hE hF d).symm ⟨η, hη⟩))
  rw [symmetricCoefficientSectionPullback_naturalMap]
  exact congrArg (fun a : SheafNaturalMap E F => a.pullback f)
    (symmetricCoefficientSectionNaturalMap_recover E F hE hF d η hη).symm

end SHIGURE.PolynomialRealizations
