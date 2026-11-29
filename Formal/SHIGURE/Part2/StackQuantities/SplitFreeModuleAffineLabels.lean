import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModule
import Formal.SHIGURE.Part2.Copying.RowsAndLabels

/-! # Named basis sections of split free modules on affine opens -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- Sheafifying the inclusion of one finitely supported basis vector and applying the free-module comparison gives the sheaf coproduct inclusion for that label. -/
private theorem tildeFinsupp_ιFree (R : CommRingCat.{u}) (X : Type u) (x : X) :
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle x) :
      ModuleCat.of R R ⟶ ModuleCat.of R (X →₀ R)) ≫
      (tildeFinsupp (R := R) X).hom =
        SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) x := by
  let H : IsColimit ((tilde.functor R).mapCocone (ModuleCat.finsuppCocone R R X)) :=
    isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R X)
  let e : (Discrete.functor (fun _ : X => ModuleCat.of R R)) ⋙ tilde.functor R ≅
      Discrete.functor (fun _ => SheafOfModules.unit (Spec R).ringCatSheaf) :=
    Discrete.natIso (fun _ => tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm _).symm H) (coproductIsCoproduct _) (Discrete.mk x)
  simpa [e, ModuleCat.finsuppCocone, SheafOfModules.ιFree, tildeSelf] using h

/-- Coefficients of actual global sections of the split free module on a spectrum. -/
def splitFreeModuleSpecSections (R : CommRingCat.{u}) (X : Type u) :
    moduleSpecΓFunctor.obj (splitFreeModule (Spec R) X) ≅
      ModuleCat.of R (X →₀ R) :=
  (moduleSpecΓFunctor.mapIso (tildeFinsupp (R := R) X)).symm ≪≫
    (tilde.isoTop (ModuleCat.of R (X →₀ R))).symm

/-- The inverse coefficient readout first realizes the finitely supported vector as a spectrum section, then applies the sheafified free-module comparison. -/
private theorem specSections_inv (R : CommRingCat.{u}) (X : Type u) :
    (splitFreeModuleSpecSections R X).inv =
      (tilde.isoTop (ModuleCat.of R (X →₀ R))).hom ≫
        moduleSpecΓFunctor.map (tildeFinsupp (R := R) X).hom := rfl

/-- The spectrum section associated to the unit coefficient is the unit regular function. -/
private theorem tilde_self_one (R : CommRingCat.{u}) :
    (tilde.isoTop (ModuleCat.of R R)).hom (1 : R) = (1 : Γ(Spec R, ⊤)) := by
  change StructureSheaf.toOpenₗ R R ⊤ (1 : R) = 1
  exact StructureSheaf.const_one _

/-- On each open, the named free section is obtained by applying its sheaf coproduct inclusion to the unit regular function. -/
private theorem freeSection_val {T : Scheme.{u}} {X : Type u} (x : X) (U : T.Opens) :
    (SheafOfModules.freeSection (R := T.ringCatSheaf) x).val (op U) =
      (SheafOfModules.ιFree (R := T.ringCatSheaf) x).val.app (op U) (1 : Γ(T, U)) := rfl

/-- The spectrum comparison retains each original named generator. -/
theorem splitFreeModuleSpecSections_inv_single (R : CommRingCat.{u}) (X : Type u) (x : X) :
    (splitFreeModuleSpecSections R X).inv (Finsupp.single x 1) =
      (SheafOfModules.freeSection (R := (Spec R).ringCatSheaf) x).val (op ⊤) := by
  let f : ModuleCat.of R R ⟶ ModuleCat.of R (X →₀ R) := ModuleCat.ofHom (Finsupp.lsingle x)
  have hn : f ≫ (tilde.isoTop (ModuleCat.of R (X →₀ R))).hom =
      (tilde.isoTop (ModuleCat.of R R)).hom ≫ moduleSpecΓFunctor.map (tilde.map f) :=
    (tilde.toOpen_map_app f ⊤).symm
  have h : f ≫ (splitFreeModuleSpecSections R X).inv =
      (tilde.isoTop (ModuleCat.of R R)).hom ≫
        moduleSpecΓFunctor.map (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) x) := by
    rw [specSections_inv, ← Category.assoc, hn, Category.assoc,
      ← CategoryTheory.Functor.map_comp, tildeFinsupp_ιFree]
  have value := congrArg (fun m : ModuleCat.of R R ⟶
      moduleSpecΓFunctor.obj (splitFreeModule (Spec R) X) => m (1 : R)) h
  change (splitFreeModuleSpecSections R X).inv (Finsupp.single x 1) =
    (moduleSpecΓFunctor.map (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) x))
      ((tilde.isoTop (ModuleCat.of R R)).hom (1 : R)) at value
  rw [tilde_self_one] at value
  change (splitFreeModuleSpecSections R X).inv (Finsupp.single x 1) =
    (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) x).val.app (op ⊤) (1 : Γ(Spec R, ⊤)) at value
  rw [freeSection_val]
  exact value


/-- If the forward module-sheaf comparison sends one local section to another, its inverse recovers the original section. -/
private theorem moduleIso_inv_app_eq {T : Scheme.{u}} {M N : T.Modules}
    (e : M ≅ N) (U : T.Opens) (x : M.val.obj (op U)) (y : N.val.obj (op U))
    (h : e.hom.val.app (op U) x = y) : e.inv.val.app (op U) y = x := by
  rw [← h]
  exact congrArg (fun m : M ⟶ M => m.val.app (op U) x) e.hom_inv_id

/-- At the whole source scheme, pullback of a global module section is evaluated by the pullback-pushforward adjunction unit. -/
private theorem modulePullbackSection_top {T T' : Scheme.{u}} (f : T' ⟶ T)
    (M : T.Modules) (s : M.sections) :
    (modulePullbackSection f M s).val (op ⊤) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤)
        (s.val (op ⊤)) := by
  have h := (modulePushforwardSectionsEquiv f ((Scheme.Modules.pullback f).obj M)).apply_symm_apply
    (SheafOfModules.sectionsMap ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) s)
  exact congrArg (fun t : ((Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj M)).sections => t.val (op ⊤)) h

/-- Restriction's actual unit is the inverse restriction/pullback comparison
applied to the actual pulled-back global section. -/
theorem restrictPullbackIso_inv_section_top {T T' : Scheme.{u}} (f : T' ⟶ T)
    [IsOpenImmersion f] (M : T.Modules) (s : M.sections) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M).val.app (op ⊤)
        ((modulePullbackSection f M s).val (op ⊤)) =
      ((Scheme.Modules.restrictAdjunction f).unit.app M).val.app (op ⊤) (s.val (op ⊤)) := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback f).app M
  have unitEq : (Scheme.Modules.restrictAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  have h := congrArg (fun m : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj M) => m.val.app (op ⊤) (s.val (op ⊤))) unitEq
  have point : e.hom.val.app (op ⊤)
      (((Scheme.Modules.restrictAdjunction f).unit.app M).val.app (op ⊤) (s.val (op ⊤))) =
      (modulePullbackSection f M s).val (op ⊤) :=
    h.trans (modulePullbackSection_top f M s).symm
  exact moduleIso_inv_app_eq e ⊤ _ _ point

/-- The affine inverse comparison reads coefficients through the actual
free pullback and restriction comparisons. -/
theorem splitFreeModuleAffineSections_inv_apply (T : Scheme.{u}) (X : Type u)
    (U : T.affineOpens) (z : X →₀ Γ(T, U.1)) :
    (splitFreeModuleAffineSections T X U).inv z =
      (affineModuleSectionsIso U.property (splitFreeModule T X)).hom
        (((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).inv.app
          (splitFreeModule T X)).val.app (op ⊤)
          ((splitFreeModulePullbackIso U.property.fromSpec X).inv.val.app (op ⊤)
            ((splitFreeModuleSpecSections Γ(T, U.1) X).inv z))) := rfl

/-- Four prescribed evaluations identify the value of the composite of four functions, in their original order. -/
private theorem point_chain_four {A B C D E : Type*}
    (f : A → B) (g : B → C) (h : C → D) (k : D → E)
    (a : A) (b : B) (c : C) (d : D) (e : E)
    (hf : f a = b) (hg : g b = c) (hh : h c = d) (hk : k d = e) :
    k (h (g (f a))) = e := by rw [hf, hg, hh, hk]

/-- The actual affine coefficient comparison sends a named standard vector
back to its original free-module section. The label set is arbitrary. -/
theorem splitFreeModuleAffineSections_inv_single (T : Scheme.{u}) (X : Type u)
    (U : T.affineOpens) (x : X) :
    (splitFreeModuleAffineSections T X U).inv (Finsupp.single x 1) =
      (SheafOfModules.freeSection (R := T.ringCatSheaf) x).val (op U.1) := by
  let f := U.property.fromSpec
  let M := splitFreeModule T X
  let s := SheafOfModules.freeSection (R := T.ringCatSheaf) x
  have h₁ := splitFreeModuleSpecSections_inv_single Γ(T, U.1) X x
  have pulled := congrArg (fun t : (splitFreeModule (Spec Γ(T, U.1)) X).sections => t.val (op ⊤))
    (splitFreeModulePullbackIso_section f x)
  have h₂ := moduleIso_inv_app_eq (splitFreeModulePullbackIso f X) ⊤
    ((modulePullbackSection f M s).val (op ⊤))
    ((SheafOfModules.freeSection (R := (Spec Γ(T, U.1)).ringCatSheaf) x).val (op ⊤)) pulled
  have h₃ := restrictPullbackIso_inv_section_top f M s
  have h₄ := (affineModuleSectionsIso_restrict_unit U.property M (s.val (op ⊤))).trans
    (PresheafOfModules.sections_property s (homOfLE (show U.1 ≤ ⊤ from le_top)).op)
  rw [splitFreeModuleAffineSections_inv_apply]
  exact point_chain_four _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄

/-- The forward map of a module isomorphism sends the inverse image of any target element back to that element. -/
private theorem moduleIso_hom_inv_apply {R : Type*} [Ring R] {M N : ModuleCat R}
    (e : M ≅ N) (y : N) : e.hom (e.inv y) = y :=
  congrArg (fun m : N ⟶ N => m y) e.inv_hom_id

/-- Actual affine sections retain every original free generator as its
standard finitely supported vector. No finiteness of labels is assumed. -/
theorem splitFreeModuleAffineSections_freeSection (T : Scheme.{u}) (X : Type u)
    (U : T.affineOpens) (x : X) :
    (splitFreeModuleAffineSections T X U).hom
        ((SheafOfModules.freeSection (R := T.ringCatSheaf) x).val (op U.1)) =
      Finsupp.single x 1 := by
  have h := congrArg (fun y => (splitFreeModuleAffineSections T X U).hom y)
    (splitFreeModuleAffineSections_inv_single T X U x)
  exact h.symm.trans (moduleIso_hom_inv_apply (splitFreeModuleAffineSections T X U) _)

end SHIGURE.StackQuantities
