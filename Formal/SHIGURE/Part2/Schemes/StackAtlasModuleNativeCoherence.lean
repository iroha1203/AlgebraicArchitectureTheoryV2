import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleFunctorTools

/-! # Native module coherence detected by actual total-category arrows -/
noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Bicategory
universe u

/-- The native module pseudofunctor retains the pullback constraints needed for structural
coherence. -/
private abbrev R : StackGeometry.SchemePF.{u} :=
  Scheme.Modules.pseudofunctor.comp Adj.forget₁

/-- Forgetting quasi-coherence preserves the actual comparison arrow. -/
theorem atlasModuleComparisonArrow {S T : Scheme.{u}} (f : S ⟶ T)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op T)))
    (N : quasiCoherentModulesPseudofunctor.obj (.mk (op S)))
    (e : (quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.obj M ≅ N) :
    atlasQuasiCoherentModulesInclusionGroth.map
      (⟨f,e.inv⟩ : (⟨S,N⟩ : CoGrothendieck quasiCoherentModulesPseudofunctor) ⟶ ⟨T,M⟩) =
      (⟨f,((ObjectProperty.ι _).mapIso e).inv⟩ :
        (⟨S,(ObjectProperty.ι _).obj N⟩ : CoGrothendieck R) ⟶ ⟨T,(ObjectProperty.ι _).obj M⟩) := by
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact atlasQuasiCoherentModulesInclusionGroth_fiber _

/-- Inverse structural arrows retain the native module unit comparison. -/
theorem atlasModuleTransition_id (T : Scheme.{u}) (M : T.Modules)
    (e : (Scheme.Modules.pullback (𝟙 T)).obj M ≅ M)
    (h : (⟨𝟙 T,e.inv⟩ : (⟨T,M⟩ : CoGrothendieck R) ⟶ ⟨T,M⟩) = 𝟙 (⟨T,M⟩ : CoGrothendieck R)) :
    e.hom = (Scheme.Modules.pullbackId T).hom.app M := by
  have hf := CoGrothendieck.Hom.congr h
  simp only [eqToHom_refl, Category.comp_id] at hf
  apply atlasIso_hom_of_inv_eq e ((Scheme.Modules.pullbackId T).app M)
  exact hf

/-- Total-category composition is precisely the native module pullback
composition, retaining its ordinary inverse pullback constraint. -/
theorem atlasModuleTransition_comp {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (M₀ : T₀.Modules) (M₁ : T₁.Modules) (M₂ : T₂.Modules)
    (ef : (Scheme.Modules.pullback f).obj M₁ ≅ M₀)
    (eg : (Scheme.Modules.pullback g).obj M₂ ≅ M₁)
    (efg : (Scheme.Modules.pullback (f ≫ g)).obj M₂ ≅ M₀)
    (h : (⟨f ≫ g,efg.inv⟩ : (⟨T₀,M₀⟩ : CoGrothendieck R) ⟶ ⟨T₂,M₂⟩) =
      (@CategoryStruct.comp (CoGrothendieck R) CoGrothendieck.categoryStruct
        ⟨T₀,M₀⟩ ⟨T₁,M₁⟩ ⟨T₂,M₂⟩ ⟨f,ef.inv⟩ ⟨g,eg.inv⟩)) :
    efg.hom = (Scheme.Modules.pullbackComp f g).inv.app M₂ ≫
      (Scheme.Modules.pullback f).map eg.hom ≫ ef.hom := by
  have hf := CoGrothendieck.Hom.congr h
  simp only [eqToHom_refl, Category.comp_id] at hf
  let d := ((Scheme.Modules.pullbackComp f g).app M₂).symm ≪≫
    (Scheme.Modules.pullback f).mapIso eg ≪≫ ef
  apply atlasIso_hom_of_inv_eq efg d
  simpa only [d, Iso.trans_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_inv, Category.assoc] using hf

end SHIGURE.SchemeDescent
