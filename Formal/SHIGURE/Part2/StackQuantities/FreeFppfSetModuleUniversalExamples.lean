import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleUniversal
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback

/-! # Original-label value compatibility on actual overlaps

Definition 6.9's original values are tested before descending the free module.
Zero assignments agree on every original splitting. On the nonempty integer
base, two copies of the identity chart detect independently specified zero
and unit assignments on the same original singleton carrier.

## Implementation notes

The negative example uses the original overlap equation itself. Invertibility
of its actual free-module comparison and faithfulness of identity pullback
would identify the zero and unit assignments. Their values differ on the
nonzero arithmetic structure module, so this equation fails.
-/

noncomputable section
namespace SHIGURE.StackQuantities.Examples

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open scoped Classical

universe u

/-- The actual zero-valued section is obtained from the zero unit-module map. -/
def originalZeroValueSection {X : Scheme.{u}} (M : X.Modules) : M.sections :=
  M.unitHomEquiv 0

/-- Reading a zero free-module map gives zero on every original label. -/
private theorem freeHomEquiv_zero {X : Scheme.{u}} (M : X.Modules) {I : Type u} (i : I) :
    M.freeHomEquiv (0 : splitFreeModule X I ⟶ M) i = originalZeroValueSection M := by
  change M.unitHomEquiv (SheafOfModules.ιFree (R := X.ringCatSheaf) i ≫ 0) = _
  rw [comp_zero]
  rfl

/-- Extending independent zero label values gives the actual zero module map. -/
private theorem extendZeroValues {X : Scheme.{u}} {D : FppfSetCarrier X}
    (s : FppfSetSplitting D) (N : X.Modules) (i : s.cover.I₀) :
    s.extendValues N i (fun _ => originalZeroValueSection _) = 0 := by
  apply (SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N)
    (I := s.Label i)).injective
  funext x
  rw [s.extendValues_generator, freeHomEquiv_zero]

/-- Zero values satisfy the original overlap predicate for every actual splitting and QC target. -/
theorem zeroOriginalValues_compatible {X : Scheme.{u}} {D : FppfSetCarrier X}
    (s : FppfSetSplitting D) (N : X.Modules) (hN : IsQuasiCoherentModule N) :
    s.ValuesCompatible N hN (fun _ _ => originalZeroValueSection _) := by
  intro Y q i j a b ha hb
  apply ObjectProperty.hom_ext
  change (Scheme.Modules.pullback a).map (s.extendValues N i (fun _ => originalZeroValueSection _)) ≫ _ =
    _ ≫ (Scheme.Modules.pullback b).map (s.extendValues N j (fun _ => originalZeroValueSection _))
  rw [extendZeroValues, extendZeroValues, CategoryTheory.Functor.map_zero,
    CategoryTheory.Functor.map_zero, zero_comp, comp_zero]

/-- The two-chart test has the nonzero integer coefficient scheme as its base. -/
abbrev compatibilityIntegerScheme := Spec (CommRingCat.of ℤ)

/-- Two copies of the identity form a genuine jointly surjective fppf cover. -/
def duplicatedIntegerCover : FppfCover.{0,0} compatibilityIntegerScheme where
  I₀ := Bool
  X _ := compatibilityIntegerScheme
  f _ := 𝟙 _
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => ⟨false, x, rfl⟩, fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- The same nonempty original singleton set sheaf is split on both identity charts. -/
def duplicatedSingletonSplitting :
    FppfSetSplitting (splitFppfSet compatibilityIntegerScheme PUnit) where
  cover := duplicatedIntegerCover
  Label _ := PUnit
  split _ := splitFppfSetPullbackIso (𝟙 _) PUnit

/-- Independent zero values agree on the same nonempty double identity cover. -/
theorem duplicatedZeroOriginalValues_compatible :
    duplicatedSingletonSplitting.ValuesCompatible (unitModule compatibilityIntegerScheme)
      (RealizationFamilies.unitModule_isQuasiCoherent _) (fun _ _ => originalZeroValueSection _) :=
  zeroOriginalValues_compatible _ _ _

/-- The actual unit section transported into the target module on an identity chart. -/
def identityPullbackUnitSection :
    ((Scheme.Modules.pullback (𝟙 compatibilityIntegerScheme)).obj
      (unitModule compatibilityIntegerScheme)).sections :=
  SheafOfModules.unitHomEquiv _
    (RealizationFamilies.unitModulePullbackIso (𝟙 compatibilityIntegerScheme)).inv

/-- The arithmetic structure module is nonzero, detected on its global unit. -/
private theorem compatibilityIntegerUnit_id_ne_zero :
    (𝟙 (unitModule compatibilityIntegerScheme)) ≠ 0 := by
  intro h
  have value := congrArg (fun f : unitModule compatibilityIntegerScheme ⟶
      unitModule compatibilityIntegerScheme => f.val.app (op ⊤)
        (1 : Γ(compatibilityIntegerScheme, ⊤))) h
  change (1 : Γ(compatibilityIntegerScheme, ⊤)) = 0 at value
  have coefficient := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom value
  exact (by decide : (1 : ℤ) ≠ 0) (by simpa only [map_one, map_zero] using coefficient)

/-- The transported section remains nonzero on the nonempty integer identity chart. -/
private theorem identityPullbackUnitSection_ne_zero : identityPullbackUnitSection ≠ originalZeroValueSection _ := by
  intro h
  have map_zero : (RealizationFamilies.unitModulePullbackIso
      (𝟙 compatibilityIntegerScheme)).inv = 0 :=
    (SheafOfModules.unitHomEquiv _).injective h
  apply compatibilityIntegerUnit_id_ne_zero
  have eq := congrArg (fun f => f ≫
    (RealizationFamilies.unitModulePullbackIso (𝟙 compatibilityIntegerScheme)).hom) map_zero
  simpa only [Iso.inv_hom_id, zero_comp] using eq

/-- Independent original-label values: zero on the first chart, unit on the second. -/
def incompatibleOriginalValues (i : duplicatedSingletonSplitting.cover.I₀)
    (_ : duplicatedSingletonSplitting.Label i) :
    ((Scheme.Modules.pullback (duplicatedSingletonSplitting.cover.f i)).obj
      (unitModule compatibilityIntegerScheme)).sections :=
  if i = true then identityPullbackUnitSection else originalZeroValueSection _

/-- The unit chart's original-label assignment has a genuinely nonzero linear extension. -/
private theorem unitValues_extension_ne_zero :
    duplicatedSingletonSplitting.extendValues (unitModule compatibilityIntegerScheme)
      true (incompatibleOriginalValues true) ≠ 0 := by
  intro h
  let N := (Scheme.Modules.pullback (𝟙 compatibilityIntegerScheme)).obj
    (unitModule compatibilityIntegerScheme)
  have value := congrArg
    (fun f : splitFreeModule compatibilityIntegerScheme PUnit ⟶ N =>
      SheafOfModules.freeHomEquiv N (I := PUnit) f PUnit.unit) h
  have generator := duplicatedSingletonSplitting.extendValues_generator
    (unitModule compatibilityIntegerScheme) true (incompatibleOriginalValues true) PUnit.unit
  have zero := freeHomEquiv_zero N (I := PUnit) PUnit.unit
  have section_zero := generator.symm.trans (value.trans zero)
  apply identityPullbackUnitSection_ne_zero
  simpa only [incompatibleOriginalValues, ↓reduceIte] using section_zero

/-- Identity pullback reflects zero morphisms through its actual comparison natural isomorphism. -/
private theorem identityPullback_reflects_zero {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (h : (Scheme.Modules.pullback (𝟙 X)).map f = 0) : f = 0 := by
  apply (cancel_epi ((Scheme.Modules.pullbackId X).hom.app M)).mp
  have nat := (Scheme.Modules.pullbackId X).hom.naturality f
  change (Scheme.Modules.pullback (𝟙 X)).map f ≫
    (Scheme.Modules.pullbackId X).hom.app N = (Scheme.Modules.pullbackId X).hom.app M ≫ f at nat
  rw [← nat, h, zero_comp, comp_zero]

/-- Actual overlap compatibility fails between the independently assigned zero and unit charts. -/
theorem incompatibleOriginalValues_not_compatible :
    ¬ duplicatedSingletonSplitting.ValuesCompatible (unitModule compatibilityIntegerScheme)
      (RealizationFamilies.unitModule_isQuasiCoherent _) incompatibleOriginalValues := by
  intro h
  have eq := congrArg (fun m => m.hom)
    (h (𝟙 compatibilityIntegerScheme) (i := false) (j := true) (𝟙 _) (𝟙 _) rfl rfl)
  change (Scheme.Modules.pullback (𝟙 compatibilityIntegerScheme)).map
      (duplicatedSingletonSplitting.extendValues (unitModule compatibilityIntegerScheme)
        false (incompatibleOriginalValues false)) ≫ _ =
    (duplicatedSingletonSplitting.moduleOverlapIso (𝟙 _) (i := false) (j := true) (𝟙 _) (𝟙 _) rfl rfl).hom ≫
      (Scheme.Modules.pullback (𝟙 compatibilityIntegerScheme)).map
        (duplicatedSingletonSplitting.extendValues (unitModule compatibilityIntegerScheme)
          true (incompatibleOriginalValues true)) at eq
  have zeroValues : incompatibleOriginalValues false = fun _ => originalZeroValueSection _ := by
    funext x
    dsimp only [incompatibleOriginalValues]
    rw [if_neg]
    exact Bool.false_ne_true
  rw [zeroValues, extendZeroValues, CategoryTheory.Functor.map_zero, zero_comp] at eq
  have pulled_zero : (Scheme.Modules.pullback (𝟙 compatibilityIntegerScheme)).map
      (duplicatedSingletonSplitting.extendValues (unitModule compatibilityIntegerScheme)
        true (incompatibleOriginalValues true)) = 0 := by
    apply (cancel_epi (duplicatedSingletonSplitting.moduleOverlapIso
      (𝟙 _) (i := false) (j := true) (𝟙 _) (𝟙 _) rfl rfl).hom).mp
    rw [comp_zero]
    exact eq.symm
  exact unitValues_extension_ne_zero (identityPullback_reflects_zero _ pulled_zero)

end SHIGURE.StackQuantities.Examples
