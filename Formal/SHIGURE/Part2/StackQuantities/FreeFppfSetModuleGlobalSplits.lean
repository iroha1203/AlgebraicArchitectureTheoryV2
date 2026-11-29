import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleSplitComparisons

/-! # The original global-splitting comparison of free set modules -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- The native right-unit triangle normalizes a chart identity readout. -/
private theorem module_test_id_readout {T Y : Scheme.{u}} (f : Y ⟶ T)
    (M : T.Modules) (N : Y.Modules) (c : (Scheme.Modules.pullback f).obj M ⟶ N) :
    (Scheme.Modules.pullbackCongr (Category.id_comp f).symm).hom.app M ≫
      (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M ≫
        (Scheme.Modules.pullback (𝟙 Y)).map c ≫
          (Scheme.Modules.pullbackId Y).hom.app N = c := by
  have h := congrArg (fun η => η.app M) (Scheme.Modules.pseudofunctor_right_unitality f)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app] at h
  change (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M ≫
    (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M at h
  rw [(Scheme.Modules.pullbackId Y).hom.naturality c]
  rw [← Category.assoc (obj := Y.Modules)
    ((Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M), h]
  change (Scheme.Modules.pullbackCongr (Category.id_comp f)).inv.app M ≫
    (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M ≫ c = c
  rw [Iso.inv_hom_id_app_assoc]

/-- Reading a descended module on its own chart is its original local counit. -/
theorem FppfSetSplitting.linearTestIso_local {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (i : s.cover.I₀) :
    s.linearTestIso (s.cover.f i) i (𝟙 _) (Category.id_comp _) =
      s.descendedLocalIso i := by
  apply Iso.ext
  rw [FppfSetSplitting.linearTestIso,
    Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    s.descendedTestIso_hom, splitFreeModulePullbackIso_id]
  change (Scheme.Modules.pullbackCongr (Category.id_comp (s.cover.f i)).symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp (𝟙 _) (s.cover.f i)).inv.app _ ≫
      (Scheme.Modules.pullback (𝟙 _)).map (s.descendedLocalIso i).hom ≫
        (Scheme.Modules.pullbackId _).hom.app _ = _
  exact module_test_id_readout _ _ _ _

/-- The identity-cover overlap reads the original two set-sheaf splittings. -/
private theorem globalSplit_cross {T : Scheme.{u}} (D : FppfSetCarrier T)
    {X Y : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (e' : D.val ≅ splitSetPresheaf T Y) :
    ((FppfSetSplitting.ofGlobalSplit D e).setCrossIso
      (FppfSetSplitting.ofGlobalSplit D e') (Iso.refl D) (𝟙 T)
      PUnit.unit PUnit.unit (𝟙 T) (𝟙 T) (Category.id_comp _) (Category.id_comp _)).hom.val =
        e.inv ≫ e'.hom := by
  apply NatTrans.ext
  funext U s
  simp [FppfSetSplitting.setCrossIso, FppfSetSplitting.onTest,
    fppfSetSplittingPullback, FppfSetSplitting.ofGlobalSplit,
    splitFppfSetPullbackIso]
  let i : (Over.map (𝟙 T)).obj U.unop ⟶ U.unop :=
    Over.homMk (𝟙 _) (by simp)
  have h := (e.inv ≫ e'.hom).naturality i.op
  simpa [splitSetPresheaf, i] using congrFun h s

/-- The actual descent comparison on global charts is their set-label linearization. -/
private theorem globalChange_local {T : Scheme.{u}} (D : FppfSetCarrier T)
    {X Y : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (e' : D.val ≅ splitSetPresheaf T Y) :
    let s := FppfSetSplitting.ofGlobalSplit D e
    let t := FppfSetSplitting.ofGlobalSplit D e'
    (Scheme.Modules.pullback (𝟙 T)).map (s.changeSplitting t).hom.hom ≫
        (t.descendedLocalIso PUnit.unit).hom =
      (s.descendedLocalIso PUnit.unit).hom ≫ (splitFreeModuleChangeSplitting e e').hom := by
  let s := FppfSetSplitting.ofGlobalSplit D e
  let t := FppfSetSplitting.ofGlobalSplit D e'
  have h := s.descendedIso_linearTest t (Iso.refl D) (𝟙 T)
    PUnit.unit PUnit.unit (𝟙 T) (𝟙 T) (Category.id_comp _) (Category.id_comp _)
  rw [s.descendedIso_refl_eq_change t] at h
  have hs := s.linearTestIso_local PUnit.unit
  have ht := t.linearTestIso_local PUnit.unit
  change s.linearTestIso (𝟙 T) PUnit.unit (𝟙 T) (Category.id_comp _) =
    s.descendedLocalIso PUnit.unit at hs
  change t.linearTestIso (𝟙 T) PUnit.unit (𝟙 T) (Category.id_comp _) =
    t.descendedLocalIso PUnit.unit at ht
  rw [hs, ht] at h
  rw [globalSplit_cross D e e'] at h
  exact h

/-- Naturality of the unit cancels the intermediate chart in a comparison. -/
private theorem globalComparison_chase {C : Type*} [Category C]
    (G : C ⥤ C) (ε : G ≅ 𝟭 C) {A B D X Y : C}
    (a : A ⟶ B) (m : B ⟶ D) (b : A ⟶ D) (ha : a ≫ m = b)
    (i : G.obj B ≅ X) (j : G.obj D ≅ Y) (α : X ⟶ Y)
    (h : G.map m ≫ j.hom = i.hom ≫ α) :
    a ≫ ε.inv.app B ≫ i.hom ≫ α = b ≫ ε.inv.app D ≫ j.hom := by
  rw [← h, ← Category.assoc (ε.inv.app B), ← ε.inv.naturality m]
  simp only [Functor.id_map, ← Category.assoc, ha]

/-- Changing a global splitting follows the original map of split set sheaves. -/
theorem freeFppfSetModuleSplitIso_hom_comp {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) {X Y : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (e' : D.val ≅ splitSetPresheaf T Y) :
    (freeFppfSetModuleSplitIso D hD e).hom ≫ (splitFreeModuleChangeSplitting e e').hom =
      (freeFppfSetModuleSplitIso D hD e').hom := by
  let s := D.splitting hD
  let t := FppfSetSplitting.ofGlobalSplit D e
  let v := FppfSetSplitting.ofGlobalSplit D e'
  have h := congrArg (fun z => z.hom.hom) (s.changeSplitting_comp t v)
  change (s.changeSplitting t).hom.hom ≫ (t.changeSplitting v).hom.hom =
    (s.changeSplitting v).hom.hom at h
  exact globalComparison_chase (Scheme.Modules.pullback (𝟙 T)) (Scheme.Modules.pullbackId T)
    (s.changeSplitting t).hom.hom (t.changeSplitting v).hom.hom
    (s.changeSplitting v).hom.hom h
    (t.descendedLocalIso PUnit.unit) (v.descendedLocalIso PUnit.unit)
    (splitFreeModuleChangeSplitting e e').hom (globalChange_local D e e')

/-- A commuting forward triangle determines the comparison of two isomorphisms. -/
private theorem iso_symm_trans_eq_of_hom_comp {C : Type*} [Category C] {A X Y : C}
    (i : A ≅ X) (j : A ≅ Y) (a : X ≅ Y) (h : i.hom ≫ a.hom = j.hom) :
    i.symm ≪≫ j = a := by
  apply Iso.ext
  apply (cancel_epi i.hom).1
  simpa only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp] using h.symm

/-- The two descended global splittings differ by the actual, possibly locally varying,
set-label isomorphism, without assuming a global permutation of the labels. -/
theorem freeFppfSetModuleSplitIso_conjugation {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) {X Y : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (e' : D.val ≅ splitSetPresheaf T Y) :
    (freeFppfSetModuleSplitIso D hD e).symm ≪≫ freeFppfSetModuleSplitIso D hD e' =
      splitFreeModuleChangeSplitting e e' :=
  iso_symm_trans_eq_of_hom_comp _ _ _ (freeFppfSetModuleSplitIso_hom_comp D hD e e')

end SHIGURE.StackQuantities
