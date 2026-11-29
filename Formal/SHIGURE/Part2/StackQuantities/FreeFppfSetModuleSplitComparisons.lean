import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackCoherence

/-! # Comparisons of actual global splittings of free set modules

Changing a splitting uses the original set-sheaf isomorphism and the
same descent comparisons used to construct the free module.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- Identifying a section with its pushforward section commutes with applying a module-sheaf morphism. -/
private theorem pushforwardSections_map {T T' : Scheme.{u}} (f : T' ⟶ T)
    {M N : T'.Modules} (g : M ⟶ N) (s : M.sections) :
    modulePushforwardSectionsEquiv f N (SheafOfModules.sectionsMap g s) =
      SheafOfModules.sectionsMap ((Scheme.Modules.pushforward f).map g)
        (modulePushforwardSectionsEquiv f M s) := by
  apply PresheafOfModules.sections_ext
  intro U
  rfl

/-- Identity pullback of a section agrees with the actual module unit comparison. -/
theorem modulePullbackSection_id (T : Scheme.{u}) (M : T.Modules) (s : M.sections) :
    SheafOfModules.sectionsMap ((Scheme.Modules.pullbackId T).hom.app M)
      (modulePullbackSection (𝟙 T) M s) = s := by
  apply (modulePushforwardSectionsEquiv (𝟙 T) M).injective
  rw [pushforwardSections_map]
  change SheafOfModules.sectionsMap _
    ((modulePushforwardSectionsEquiv (𝟙 T) _)
      ((modulePushforwardSectionsEquiv (𝟙 T) _).symm _)) = _
  rw [Equiv.apply_symm_apply, ← SheafOfModules.sectionsMap_comp]
  have h := unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T))
    (Scheme.Modules.pullbackId T).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  have h' : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 T)).map ((Scheme.Modules.pullbackId T).hom.app M) =
        (Scheme.Modules.pushforwardId T).inv.app M := by
    simpa using h.symm
  rw [h']
  apply PresheafOfModules.sections_ext
  intro U
  rfl

/-- Pulling a section along the identity is the inverse identity comparison. -/
theorem modulePullbackSection_id_eq (T : Scheme.{u}) (M : T.Modules) (s : M.sections) :
    modulePullbackSection (𝟙 T) M s =
      SheafOfModules.sectionsMap ((Scheme.Modules.pullbackId T).inv.app M) s := by
  have h := congrArg (SheafOfModules.sectionsMap ((Scheme.Modules.pullbackId T).inv.app M))
    (modulePullbackSection_id T M s)
  rw [← SheafOfModules.sectionsMap_comp, Iso.hom_inv_id_app,
    SheafOfModules.sectionsMap_id] at h
  exact h

/-- The original free-module pullback comparison at the identity is the native unit. -/
theorem splitFreeModulePullbackIso_id (T : Scheme.{u}) (X : Type u) :
    splitFreeModulePullbackIso (𝟙 T) X =
      (Scheme.Modules.pullbackId T).app (splitFreeModule T X) := by
  let M := splitFreeModule T X
  let e := (Scheme.Modules.pullbackId T).app M
  let d := splitFreeModulePullbackIso (𝟙 T) X
  have h : e.inv ≫ d.hom = 𝟙 M := by
    apply (SheafOfModules.freeHomEquiv M).injective
    funext x
    have read : (SheafOfModules.freeHomEquiv M) (e.inv ≫ d.hom) x =
      SheafOfModules.sectionsMap (e.inv ≫ d.hom)
        (SheafOfModules.freeSection (R := T.ringCatSheaf) x) := by
      simpa only [Category.id_comp (obj := T.Modules)] using
        (SheafOfModules.freeHomEquiv_comp_apply (𝟙 M) (e.inv ≫ d.hom) x)
    rw [read, SheafOfModules.sectionsMap_comp]
    have hid := modulePullbackSection_id_eq T M
      (SheafOfModules.freeSection (R := T.ringCatSheaf) x)
    change modulePullbackSection (𝟙 T) M _ = SheafOfModules.sectionsMap e.inv _ at hid
    rw [← hid]
    exact splitFreeModulePullbackIso_section (𝟙 T) x
  apply Iso.ext
  apply (cancel_epi e.inv).1
  exact h.trans e.inv_hom_id.symm

/-- Changing original splitting covers is transitive as an actual module isomorphism. -/
theorem FppfSetSplitting.changeSplitting_comp {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s t v : FppfSetSplitting D) :
    s.changeSplitting t ≪≫ t.changeSplitting v = s.changeSplitting v := by
  rw [← s.descendedIso_refl_eq_change t, ← t.descendedIso_refl_eq_change v,
    ← s.descendedIso_refl_eq_change v, s.descendedIso_comp t v]
  rfl

end SHIGURE.StackQuantities
