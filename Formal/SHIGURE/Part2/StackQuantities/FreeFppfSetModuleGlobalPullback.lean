import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleGlobalSplits
import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackNaturalityComparison
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Pullback of the original global splitting of a free set module -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- Identify the globally descended module with the free module by removing identity
pullback and then using the single local trivialization. -/
private def globalReadout {T : Scheme.{u}} {D : FppfSetCarrier T} {X : Type u}
    (e : D.val ≅ splitSetPresheaf T X) :
    (FppfSetSplitting.ofGlobalSplit D e).descendedModule.obj ≅ splitFreeModule T X :=
  ((Scheme.Modules.pullbackId T).app _).symm ≪≫
    (FppfSetSplitting.ofGlobalSplit D e).descendedLocalIso PUnit.unit

/-- The global readout first inserts identity pullback, then applies the local
trivialization of the globally split module. -/
private theorem globalReadout_hom {T : Scheme.{u}} {D : FppfSetCarrier T} {X : Type u}
    (e : D.val ≅ splitSetPresheaf T X) :
    (globalReadout (X := X) e).hom =
      (Scheme.Modules.pullbackId T).inv.app (FppfSetSplitting.ofGlobalSplit D e).descendedModule.obj ≫
        ((FppfSetSplitting.ofGlobalSplit D e).descendedLocalIso PUnit.unit).hom := rfl

/-- The pullback coherence maps for composing with the target identity equal
pullback of the inverse identity comparison. -/
private theorem module_left_unit_readout {T Y : Scheme.{u}} (f : Y ⟶ T)
    (M : T.Modules) :
    (Scheme.Modules.pullbackCongr (Category.comp_id f).symm).hom.app M ≫
      (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app M =
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId T).inv.app M) := by
  apply (cancel_mono ((Scheme.Modules.pullback f).map
    ((Scheme.Modules.pullbackId T).hom.app M))).1
  rw [Category.assoc, modulePullback_mapId_hom]
  simp only [Iso.inv_hom_id_app_assoc]
  change (Scheme.Modules.pullbackCongr (Category.comp_id f)).inv.app M ≫
    (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app M = _
  rw [Iso.inv_hom_id_app]
  rw [← modulePullback_mapId_hom, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

/-- The quasi-coherent module pseudofunctor used to express descent comparisons
before forgetting to ordinary scheme modules. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Forgetting quasi-coherence sends pseudofunctor composition to the inverse
of the module pullback composition isomorphism. -/
private theorem qcMapComp_underlying {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (M : Q.obj (.mk (op T))) :
    (ObjectProperty.ι _).mapIso ((Cat.Hom.toNatIso (Q.mapComp f.op.toLoc g.op.toLoc)).app M) =
      ((Scheme.Modules.pullbackComp g f).app M.obj).symm := rfl

/-- For a specified composite base map, the forgotten composition comparison
first changes that base map and then splits the iterated pullback. -/
private theorem qcMapComp'_hom {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (q : V ⟶ T) (hq : g ≫ f = q) (M : Q.obj (.mk (op T))) :
    (ObjectProperty.ι _).map
      ((Q.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) hq)).hom.toNatTrans.app M) =
      (Scheme.Modules.pullbackCongr hq.symm).hom.app M.obj ≫
        (Scheme.Modules.pullbackComp g f).inv.app M.obj := by
  subst q
  change (ObjectProperty.ι _).map
    ((Q.mapComp' f.op.toLoc g.op.toLoc (f.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app M) = _
  rw [Q.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  exact congrArg Iso.hom (qcMapComp_underlying f g M)

/-- Evaluating a descent isomorphism and applying a functor gives the image
of its component at the chosen cover index. -/
private theorem evaluationIso_hom {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {T : C}
    {ι : Type*} {X : ι → C} (f : ∀ i, X i ⟶ T)
    {A B : F.DescentData f} (e : A ≅ B) (i : ι)
    {V : Type*} [Category V] (G : F.obj (.mk (op (X i))) ⥤ V) :
    (G.mapIso ((descentEvaluation F f i).mapIso e)).hom = G.map (e.hom.hom i) := rfl

/-- The local module trivialization is the underlying component of the
descent comparison on the chosen cover member. -/
private theorem localIso_hom {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (i : s.cover.I₀) :
    (s.descendedLocalIso i).hom =
      (ObjectProperty.ι _).map (s.descendedModuleComparison.hom.hom i) :=
  evaluationIso_hom Q s.cover.f s.descendedModuleComparison i (ObjectProperty.ι _)

/-- Forgetting quasi-coherence commutes with pulling back a module morphism. -/
private theorem qcPullback_map {T Y : Scheme.{u}} (f : Y ⟶ T)
    {M N : Q.obj (.mk (op T))} (m : M ⟶ N) :
    (ObjectProperty.ι _).map ((Q.map f.op.toLoc).toFunctor.map m) =
      (Scheme.Modules.pullback f).map ((ObjectProperty.ι _).map m) := rfl

/-- A functor sends a composite to the concatenation of the supplied
factorizations of its two mapped arrows. -/
private theorem mappedComp_chase {C V : Type*} [Category C] [Category V]
    (F : C ⥤ V) {A B D : C} {W : V} (a : A ⟶ B) (b : B ⟶ D)
    (u : F.obj A ⟶ W) (v : W ⟶ F.obj B) (w : F.obj B ⟶ F.obj D)
    (ha : F.map a = u ≫ v) (hb : F.map b = w) :
    F.map (a ≫ b) = u ≫ v ≫ w := by
  rw [CategoryTheory.Functor.map_comp, ha, hb, Category.assoc]

/-- The underlying test-map comparison changes the composite base map,
splits pullback composition, and pulls back the chosen local morphism. -/
private theorem qcTestMap_underlying {T U Y : Scheme.{u}} (f : U ⟶ T) (a : Y ⟶ U)
    (q : Y ⟶ T) (ha : a ≫ f = q) (M : Q.obj (.mk (op T)))
    (N : Q.obj (.mk (op U))) (c : (Q.map f.op.toLoc).toFunctor.obj M ⟶ N)
    (u : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj) (hc : c.hom = u) :
    (ObjectProperty.ι _).map
      ((Q.mapComp' f.op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M ≫
        (Q.map a.op.toLoc).toFunctor.map c) =
    (Scheme.Modules.pullbackCongr ha.symm).hom.app M.obj ≫
      (Scheme.Modules.pullbackComp a f).inv.app M.obj ≫
        (Scheme.Modules.pullback a).map u :=
  mappedComp_chase (ObjectProperty.ι _) _ _ _ _ _
    (qcMapComp'_hom f a q ha M)
    ((qcPullback_map a c).trans (congrArg (Scheme.Modules.pullback a).map hc))

/-- Postcomposing a factorized arrow appends the same final readout to
its three-arrow factorization. -/
private theorem postcomp_readout {C : Type*} [Category C] {A B D E L : C}
    (a : A ⟶ E) (b : A ⟶ B) (c : B ⟶ D) (d : D ⟶ E) (l : E ⟶ L)
    (h : a = b ≫ c ≫ d) : a ≫ l = b ≫ c ≫ d ≫ l := by
  rw [h]
  simp only [Category.assoc]

/-- A linear test readout forgets quasi-coherence in the descended test
comparison and then identifies pullback of the split free module. -/
private theorem linearTest_hom {T Y : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.linearTestIso q i a ha).hom =
      (ObjectProperty.ι _).map (s.descendedTestIso q i a ha).hom ≫
        (splitFreeModulePullbackIso a (s.Label i)).hom := rfl

/-- A linear test readout expands into base-map transport, pullback
composition, the pulled-back local trivialization, and free-module pullback. -/
private theorem linearTest_underlying {T Y : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.linearTestIso q i a ha).hom =
    (Scheme.Modules.pullbackCongr ha.symm).hom.app s.descendedModule.obj ≫
      (Scheme.Modules.pullbackComp a (s.cover.f i)).inv.app s.descendedModule.obj ≫
        (Scheme.Modules.pullback a).map (s.descendedLocalIso i).hom ≫
          (splitFreeModulePullbackIso a (s.Label i)).hom := by
  rw [linearTest_hom]
  have h := congrArg ((ObjectProperty.ι _).map) (s.descendedTestIso_hom q i a ha)
  have hn := qcTestMap_underlying (s.cover.f i) a q ha s.descendedModule
    (s.moduleDescentData.obj i) (s.descendedModuleComparison.hom.hom i)
    (s.descendedLocalIso i).hom (localIso_hom s i).symm
  rw [postcomp_readout _ _ _ _ (splitFreeModulePullbackIso a (s.Label i)).hom (h.trans hn)]

/-- Testing a global splitting along a base map equals pulling back its
global readout and then applying the free-module pullback comparison. -/
private theorem globalReadout_linearTest {T Y : Scheme.{u}} {D : FppfSetCarrier T}
    {X : Type u} (e : D.val ≅ splitSetPresheaf T X) (f : Y ⟶ T) :
    ((FppfSetSplitting.ofGlobalSplit D e).linearTestIso f PUnit.unit f
      (Category.comp_id f)).hom =
    (Scheme.Modules.pullback f).map (globalReadout (X := X) e).hom ≫
      (splitFreeModulePullbackIso f X).hom := by
  let s := FppfSetSplitting.ofGlobalSplit D e
  have h := linearTest_underlying s f PUnit.unit f (Category.comp_id f)
  change (s.linearTestIso f PUnit.unit f _).hom = _
  rw [h]
  change (Scheme.Modules.pullbackCongr (Category.comp_id f).symm).hom.app s.descendedModule.obj ≫
    (Scheme.Modules.pullbackComp f (𝟙 T)).inv.app s.descendedModule.obj ≫
    (Scheme.Modules.pullback f).map (s.descendedLocalIso PUnit.unit).hom ≫ _ = _
  rw [← Category.assoc (obj := Y.Modules)
    ((Scheme.Modules.pullbackCongr (Category.comp_id f).symm).hom.app _),
    module_left_unit_readout]
  simp only [globalReadout, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-- Inserting identity pullback on the source and recombining pullbacks
equals transport along the identity-composite base-map equality. -/
private theorem module_right_unit_readout {T Y : Scheme.{u}} (f : Y ⟶ T)
    (M : T.Modules) :
    (Scheme.Modules.pullbackId Y).inv.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app M =
    (Scheme.Modules.pullbackCongr (Category.id_comp f).symm).hom.app M := by
  have h := congrArg (fun η => η.app M) (Scheme.Modules.pseudofunctor_right_unitality f)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app] at h
  change (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M ≫
    (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback f).obj M) =
    (Scheme.Modules.pullbackCongr (Category.id_comp f)).hom.app M at h
  have hi : ((Scheme.Modules.pullbackComp (𝟙 Y) f).app M).symm ≪≫
      (Scheme.Modules.pullbackId Y).app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr (Category.id_comp f)).app M := by
    apply Iso.ext
    exact h
  exact congrArg Iso.inv hi

/-- Naturality of an identity-functor comparison moves two successive
readout equations across its inverse components. -/
private theorem identity_readout {C : Type*} [Category C] (G : C ⥤ C)
    (ε : G ≅ 𝟭 C) {A B N L : C} (d : A ⟶ B) (c : B ⟶ N)
    (l : G.obj N ⟶ L) (r : G.obj B ⟶ L) (v : G.obj A ⟶ L)
    (hc : G.map c ≫ l = r) (hd : G.map d ≫ r = v) :
    d ≫ c ≫ ε.inv.app N ≫ l = ε.inv.app A ≫ v := by
  have nc : c ≫ ε.inv.app N = ε.inv.app B ≫ G.map c := ε.inv.naturality c
  have nd : d ≫ ε.inv.app B = ε.inv.app A ≫ G.map d := ε.inv.naturality d
  calc
    _ = d ≫ ε.inv.app B ≫ G.map c ≫ l := by
      rw [← Category.assoc c, nc, Category.assoc]
    _ = ε.inv.app A ≫ G.map d ≫ G.map c ≫ l := by
      rw [← Category.assoc d, nd, Category.assoc]
    _ = _ := by rw [hc, hd]

/-- The set comparison from the pulled-back constant global splitting
to the target constant global splitting fixes every label. -/
private theorem constant_global_cross {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u)
    (a : T' ⟶ pullback f (𝟙 T)) (ha : a ≫ pullback.fst f (𝟙 T) = 𝟙 T') :
    let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
    let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
    ((s.pullback f).setCrossIso v (Iso.refl _) (𝟙 T') PUnit.unit PUnit.unit
      a (𝟙 T') ha (Category.id_comp _)).hom.val = 𝟙 (splitSetPresheaf T' X) := by
  ext U x
  simp [FppfSetSplitting.setCrossIso, FppfSetSplitting.onTest,
    fppfSetSplittingPullback, FppfSetSplitting.pullback,
    FppfSetSplitting.ofGlobalSplit, splitFppfSetPullbackIso, splitFppfSet, splitSetPresheaf]

/-- The underlying module comparison goes from pullback of the descended
module to the module descended from the pulled-back splitting. -/
private def pullbackModuleIso {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) :
    (Scheme.Modules.pullback f).obj s.descendedModule.obj ≅
      (s.pullback f).descendedModule.obj :=
  (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f)

/-- The underlying module isomorphism carries descent from the source
splitting to descent from the target splitting along the set isomorphism. -/
private def comparisonModuleIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D') :
    s.descendedModule.obj ≅ t.descendedModule.obj :=
  (ObjectProperty.ι _).mapIso (s.descendedIso t e)

/-- Reading the pullback descent comparison on a test scheme agrees
with recombining pullbacks and reading the original splitting there. -/
private theorem pullbackModuleIso_linearTest {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) {Y : Scheme.{u}} (q : Y ⟶ T')
    (i : s.cover.I₀) (a : Y ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (Scheme.Modules.pullback q).map (pullbackModuleIso s f).hom ≫
      ((s.pullback f).linearTestIso q i a ha).hom =
    (Scheme.Modules.pullbackComp q f).hom.app s.descendedModule.obj ≫
      (s.linearTestIso (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
        (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])).hom :=
  s.descendedPullbackIso_linearTest f q i a ha

/-- Reading a change of splitting in target coordinates equals the
source readout followed by linearization of the set-coordinate change. -/
private theorem comparisonModuleIso_linearTest {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D')
    {Y : Scheme.{u}} (q : Y ⟶ T) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Scheme.Modules.pullback q).map (comparisonModuleIso s t e).hom ≫
      (t.linearTestIso q j b hb).hom =
    (s.linearTestIso q i a ha).hom ≫
      splitSetFreeModuleMap Y (s.setCrossIso t e q i j a b ha hb).hom.val :=
  s.descendedIso_linearTest t e q i j a b ha hb

/-- Pulling back a change of splitting and then descending agrees with
first descending the pullback and then changing its splitting. -/
private theorem pullback_comparison_naturality {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) (f : T' ⟶ T) :
    (Scheme.Modules.pullback f).map (comparisonModuleIso s t (Iso.refl _)).hom ≫
      (pullbackModuleIso t f).hom =
    (pullbackModuleIso s f).hom ≫
      (comparisonModuleIso (s.pullback f) (t.pullback f) (Iso.refl _)).hom := by
  have h := congrArg Iso.hom (s.descendedIso_pullback t (Iso.refl _) f)
  simpa only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_refl] using h

/-- The identity pullback and composition comparisons reduce a test
readout over the identity composite to the readout over the original map. -/
private theorem identity_linearTest_readout {T Y : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : Y ⟶ T) (i : s.cover.I₀)
    (b : Y ⟶ s.cover.X i) (hb : b ≫ s.cover.f i = f)
    (hb' : b ≫ s.cover.f i = 𝟙 Y ≫ f) :
    (Scheme.Modules.pullbackId Y).inv.app ((Scheme.Modules.pullback f).obj s.descendedModule.obj) ≫
      (Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app s.descendedModule.obj ≫
        (s.linearTestIso (𝟙 Y ≫ f) i b hb').hom =
      (s.linearTestIso f i b hb).hom := by
  rw [← Category.assoc, module_right_unit_readout]
  exact s.linearTestIso_congr_base (Category.id_comp f).symm i b hb hb'

/-- In the target global trivialization, comparison from the pulled-back
constant splitting has exactly its linear test readout. -/
private theorem constant_global_comparison_local {T T' : Scheme.{u}}
    (f : T' ⟶ T) (X : Type u) (a : T' ⟶ pullback f (𝟙 T))
    (ha : a ≫ pullback.fst f (𝟙 T) = 𝟙 T') :
    let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
    let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
    (Scheme.Modules.pullback (𝟙 T')).map
      (comparisonModuleIso (s.pullback f) v (Iso.refl _)).hom ≫
        (v.descendedLocalIso PUnit.unit).hom =
      ((s.pullback f).linearTestIso (𝟙 T') PUnit.unit a ha).hom := by
  dsimp only
  let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
  let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
  have hc := comparisonModuleIso_linearTest (s.pullback f) v (Iso.refl _) (𝟙 T')
    PUnit.unit PUnit.unit a (𝟙 T') ha (Category.id_comp _)
  have hv := v.linearTestIso_local PUnit.unit
  change v.linearTestIso (𝟙 T') PUnit.unit (𝟙 T') _ = v.descendedLocalIso PUnit.unit at hv
  rw [hv, constant_global_cross f X a ha] at hc
  erw [splitSetFreeModuleMap_id, Category.comp_id] at hc
  exact hc

/-- A target morphism realizing the pulled-back test readout converts
the pullback descent comparison into the original splitting test readout. -/
private theorem splitting_target_readout {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) (i : s.cover.I₀)
    (a : T' ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = 𝟙 T') (N : T'.Modules)
    (c : (s.pullback f).descendedModule.obj ⟶ N)
    (l : (Scheme.Modules.pullback (𝟙 T')).obj N ⟶ splitFreeModule T' (s.Label i))
    (hc : (Scheme.Modules.pullback (𝟙 T')).map c ≫ l =
      ((s.pullback f).linearTestIso (𝟙 T') i a ha).hom) :
    (pullbackModuleIso s f).hom ≫ c ≫ (Scheme.Modules.pullbackId T').inv.app N ≫ l =
      (Scheme.Modules.pullbackId T').inv.app ((Scheme.Modules.pullback f).obj s.descendedModule.obj) ≫
        (Scheme.Modules.pullbackComp (𝟙 T') f).hom.app s.descendedModule.obj ≫
          (s.linearTestIso (𝟙 T' ≫ f) i (a ≫ s.cover.pullbackHom f i)
            (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])).hom := by
  rw [identity_readout (Scheme.Modules.pullback (𝟙 T')) (Scheme.Modules.pullbackId T')
    (pullbackModuleIso s f).hom c l _ _ hc
    (pullbackModuleIso_linearTest s f (𝟙 T') i a ha)]

/-- The route through pullback descent and the target constant global
splitting becomes the original splitting readout on the identity test scheme. -/
private theorem constant_global_target_readout {T T' : Scheme.{u}}
    (f : T' ⟶ T) (X : Type u) (a : T' ⟶ pullback f (𝟙 T))
    (ha : a ≫ pullback.fst f (𝟙 T) = 𝟙 T') :
    let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
    let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
    (pullbackModuleIso s f).hom ≫
      (comparisonModuleIso (s.pullback f) v (Iso.refl _)).hom ≫ (globalReadout (D := splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))).hom =
    (Scheme.Modules.pullbackId T').inv.app ((Scheme.Modules.pullback f).obj s.descendedModule.obj) ≫
      (Scheme.Modules.pullbackComp (𝟙 T') f).hom.app s.descendedModule.obj ≫
        (s.linearTestIso (𝟙 T' ≫ f) PUnit.unit (a ≫ s.cover.pullbackHom f PUnit.unit)
          (by
            rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc]
            change (a ≫ pullback.fst f (𝟙 T)) ≫ f = (𝟙 T') ≫ f
            rw [ha])).hom := by
  dsimp only
  rw [globalReadout_hom]
  let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
  let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
  rw [splitting_target_readout s f PUnit.unit a ha v.descendedModule.obj
    (comparisonModuleIso (s.pullback f) v (Iso.refl _)).hom
    (v.descendedLocalIso PUnit.unit).hom (constant_global_comparison_local f X a ha)]

/-- The original splitting readout on the identity test scheme reduces
to pullback of its global readout followed by free-module pullback. -/
private theorem constant_global_source_readout {T T' : Scheme.{u}}
    (f : T' ⟶ T) (X : Type u) (a : T' ⟶ pullback f (𝟙 T))
    (ha : a ≫ pullback.fst f (𝟙 T) = 𝟙 T') :
    let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
    (Scheme.Modules.pullbackId T').inv.app ((Scheme.Modules.pullback f).obj s.descendedModule.obj) ≫
      (Scheme.Modules.pullbackComp (𝟙 T') f).hom.app s.descendedModule.obj ≫
        (s.linearTestIso (𝟙 T' ≫ f) PUnit.unit (a ≫ s.cover.pullbackHom f PUnit.unit)
          (by
            rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc]
            change (a ≫ pullback.fst f (𝟙 T)) ≫ f = (𝟙 T') ≫ f
            rw [ha])).hom =
    (Scheme.Modules.pullback f).map (globalReadout (D := splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))).hom ≫
      (splitFreeModulePullbackIso f X).hom := by
  dsimp only
  let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
  have leg : a ≫ s.cover.pullbackHom f PUnit.unit = f := by
    change a ≫ pullback.snd f (𝟙 T) = f
    have w := congrArg (fun h => a ≫ h) (pullback.condition (f := f) (g := 𝟙 T))
    simpa only [← Category.assoc, ha, Category.id_comp, Category.comp_id] using w.symm
  have hb : (a ≫ s.cover.pullbackHom f PUnit.unit) ≫ s.cover.f PUnit.unit = f := by
    rw [leg]
    exact Category.comp_id f
  rw [identity_linearTest_readout s f PUnit.unit
    (a ≫ s.cover.pullbackHom f PUnit.unit) hb (by rw [hb, Category.id_comp])]
  rw [s.linearTestIso_congr_leg f PUnit.unit leg hb (Category.comp_id f)]
  erw [globalReadout_linearTest (D := splitFppfSet T X) (X := X)
    (Iso.refl (splitSetPresheaf T X)) f]

/-- For the constant global splittings, pulling back the source readout
agrees with pullback descent, change to the target splitting, and target readout. -/
private theorem constant_global_pullback {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    let s := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
    let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
    (Scheme.Modules.pullback f).map (globalReadout (D := splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))).hom ≫
      (splitFreeModulePullbackIso f X).hom =
    (pullbackModuleIso s f).hom ≫
      (comparisonModuleIso (s.pullback f) v (Iso.refl _)).hom ≫ (globalReadout (D := splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))).hom := by
  dsimp only
  let a : T' ⟶ pullback f (𝟙 T) := pullback.lift (𝟙 T') f (by simp)
  have ha : a ≫ pullback.fst f (𝟙 T) = 𝟙 T' := pullback.lift_fst _ _ _
  rw [constant_global_target_readout f X a ha, constant_global_source_readout f X a ha]

/-- The chosen free-module splitting readout factors through the change
from the chosen local splitting to the specified global splitting. -/
private theorem splittingReadout_hom {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) {X : Type u} (e : D.val ≅ splitSetPresheaf T X) :
    (freeFppfSetModuleSplitIso D hD e).hom =
      (comparisonModuleIso (D.splitting hD) (FppfSetSplitting.ofGlobalSplit D e)
        (Iso.refl D)).hom ≫ (globalReadout (X := X) e).hom := by
  unfold comparisonModuleIso
  rw [(D.splitting hD).descendedIso_refl_eq_change]
  rfl

/-- Two successive changes of splitting for the same carrier compose
to the direct change between the first and last descended modules. -/
private theorem descendedIso_chain {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t v : FppfSetSplitting D) :
    (comparisonModuleIso s t (Iso.refl D)).hom ≫
      (comparisonModuleIso t v (Iso.refl D)).hom =
    (comparisonModuleIso s v (Iso.refl D)).hom := by
  have h := congrArg (fun e => e.hom.hom)
    (s.descendedIso_comp t v (Iso.refl D) (Iso.refl D))
  simpa only [Iso.refl_trans] using h

/-- Naturality, the global readout square, and two comparison factorizations
identify the two routes through the final pullback readout diagram. -/
private theorem global_pullback_chase {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B L : C} {P Q V W Z : D}
    (a : A ⟶ B) (r : B ⟶ L) (l : F.obj L ⟶ Z)
    (m : F.obj B ⟶ Q) (p : F.obj A ⟶ P) (b : P ⟶ Q)
    (k : Q ⟶ V) (c : P ⟶ W) (v : W ⟶ V) (z : P ⟶ V) (w : V ⟶ Z)
    (hn : F.map a ≫ m = p ≫ b)
    (hg : F.map r ≫ l = m ≫ k ≫ w)
    (hb : b ≫ k = z) (hc : c ≫ v = z) :
    F.map (a ≫ r) ≫ l = (p ≫ c) ≫ v ≫ w := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hg]
  rw [← Category.assoc (F.map a), hn]
  simp only [Category.assoc]
  rw [← Category.assoc b, hb, ← hc]
  simp only [Category.assoc]

/-- The original global splitting of a constant fppf set sheaf commutes
with arbitrary scheme pullback and the actual free-module comparison. -/
theorem freeFppfSetModuleSplitIso_constant_pullback {T T' : Scheme.{u}}
    (f : T' ⟶ T) (X : Type u)
    (hX : (splitFppfSet T X).IsLocallySplit)
    (hX' : (splitFppfSet T' X).IsLocallySplit) :
    (Scheme.Modules.pullback f).map
      (freeFppfSetModuleSplitIso (splitFppfSet T X) hX (Iso.refl _)).hom ≫
        (splitFreeModulePullbackIso f X).hom =
    (freeFppfSetModulePullbackIso (splitFppfSet T X) hX f).hom ≫
      (freeFppfSetModuleSplitIso (splitFppfSet T' X) hX' (Iso.refl _)).hom := by
  let s := (splitFppfSet T X).splitting hX
  let t := FppfSetSplitting.ofGlobalSplit (splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))
  let c := (splitFppfSet T' X).splitting hX'
  let v := FppfSetSplitting.ofGlobalSplit (splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))
  have hn' := pullback_comparison_naturality s t f
  rw [splittingReadout_hom, splittingReadout_hom,
    freeFppfSetModulePullbackIso_eq_descendedIso]
  exact global_pullback_chase (Scheme.Modules.pullback f)
    (comparisonModuleIso s t (Iso.refl _)).hom (globalReadout (D := splitFppfSet T X) (X := X) (Iso.refl (splitSetPresheaf T X))).hom
    (splitFreeModulePullbackIso f X).hom
    (pullbackModuleIso t f).hom (pullbackModuleIso s f).hom
    (comparisonModuleIso (s.pullback f) (t.pullback f) (Iso.refl _)).hom
    (comparisonModuleIso (t.pullback f) v (Iso.refl _)).hom
    (comparisonModuleIso (s.pullback f) c (Iso.refl _)).hom
    (comparisonModuleIso c v (Iso.refl _)).hom
    (comparisonModuleIso (s.pullback f) v (Iso.refl _)).hom
    (globalReadout (D := splitFppfSet T' X) (X := X) (Iso.refl (splitSetPresheaf T' X))).hom
    hn' (constant_global_pullback f X)
    (descendedIso_chain (s.pullback f) (t.pullback f) v)
    (descendedIso_chain (s.pullback f) c v)

end SHIGURE.StackQuantities
