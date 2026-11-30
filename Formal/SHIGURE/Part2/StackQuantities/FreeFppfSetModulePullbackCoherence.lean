import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleFunctoriality
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Local pullback comparisons for free modules on locally split fppf set sheaves -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- The scheme-indexed pseudofunctor of quasi-coherent modules and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Forgetting quasi-coherence sends the pseudofunctor composition isomorphism
to the inverse module pullback comparison, from composite to iterated pullback. -/
private theorem qcMapComp_underlying {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (M : Q.obj (.mk (op T))) :
    (ObjectProperty.ι _).mapIso ((Cat.Hom.toNatIso (Q.mapComp f.op.toLoc g.op.toLoc)).app M) =
      ((Scheme.Modules.pullbackComp g f).app M.obj).symm := rfl

/-- Forgetting quasi-coherence commutes with pulling back a morphism of modules. -/
private theorem qcPullbackMap_ι {T U : Scheme.{u}} (f : U ⟶ T)
    {M N : Q.obj (.mk (op T))} (m : M ⟶ N) :
    (ObjectProperty.ι _).map ((Q.map f.op.toLoc).toFunctor.map m) =
      (Scheme.Modules.pullback f).map ((ObjectProperty.ι _).map m) := rfl

/-- The forward pseudofunctor composition constraint, after forgetting
quasi-coherence, is the inverse module pullback composition map. -/
private theorem qcMapComp'_hom_ι {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (M : Q.obj (.mk (op T))) :
    (ObjectProperty.ι _).map
        ((Q.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).hom.toNatTrans.app M) =
      (Scheme.Modules.pullbackComp g f).inv.app M.obj := by
  change (ObjectProperty.ι _).map
    ((Q.mapComp' f.op.toLoc g.op.toLoc (f.op.toLoc ≫ g.op.toLoc) rfl).hom.toNatTrans.app M) = _
  rw [Q.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  exact congrArg Iso.hom (qcMapComp_underlying f g M)

/-- The inverse pseudofunctor composition constraint, after forgetting
quasi-coherence, is the forward module map from iterated to composite pullback. -/
private theorem qcMapComp'_inv_ι {T U V : Scheme.{u}} (f : U ⟶ T) (g : V ⟶ U)
    (M : Q.obj (.mk (op T))) :
    (ObjectProperty.ι _).map
        ((Q.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl).inv.toNatTrans.app M) =
      (Scheme.Modules.pullbackComp g f).hom.app M.obj := by
  change (ObjectProperty.ι _).map
    ((Q.mapComp' f.op.toLoc g.op.toLoc (f.op.toLoc ≫ g.op.toLoc) rfl).inv.toNatTrans.app M) = _
  rw [Q.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  exact congrArg Iso.inv (qcMapComp_underlying f g M)


/-- A chart reading followed by the canonical free-module pullback comparison. -/
def FppfSetSplitting.linearTestIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Scheme.Modules.pullback q).obj s.descendedModule.obj ≅ splitFreeModule Y (s.Label i) :=
  (ObjectProperty.ι _).mapIso (s.descendedTestIso q i a ha) ≪≫
    splitFreeModulePullbackIso a (s.Label i)



/-- The forward component of the pulled free-module descent comparison is the
canonical map from the pullback of a split free module to the split free module. -/
private theorem moduleDescentPullbackIso_ι_component {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T) (i : s.cover.I₀) :
    (ObjectProperty.ι _).map ((s.moduleDescentPullbackIso f).hom.hom i) =
      (splitFreeModulePullbackIso (s.cover.pullbackHom f i) (s.Label i)).hom := rfl

/-- The linear chart reading first applies the underlying descended chart
isomorphism and then the canonical split free-module pullback map. -/
private theorem FppfSetSplitting.linearTestIso_hom {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.linearTestIso q i a ha).hom =
      (ObjectProperty.ι _).map (s.descendedTestIso q i a ha).hom ≫
        (splitFreeModulePullbackIso a (s.Label i)).hom := rfl

/-- Reading a descended sheaf isomorphism in target free-module coordinates equals
reading in source coordinates and applying the linearization of the induced label map. -/
theorem FppfSetSplitting.descendedIso_linearTest {T : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (e : D ≅ D') {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (j : t.cover.I₀) (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Scheme.Modules.pullback q).map (s.descendedIso t e).hom.hom ≫
        (t.linearTestIso q j b hb).hom =
      (s.linearTestIso q i a ha).hom ≫
        splitSetFreeModuleMap Y (s.setCrossIso t e q i j a b ha hb).hom.val := by
  have h := congrArg (fun k : (Q.map q.op.toLoc).toFunctor.obj s.descendedModule ⟶
      (Q.map b.op.toLoc).toFunctor.obj (t.moduleDescentData.obj j) => k.hom)
    (s.descendedIso_test t e q i j a b ha hb)
  generalize he : (s.descendedIso t e).hom = m at h ⊢
  let A := splitFreeModulePullbackIso a (s.Label i)
  let B := splitFreeModulePullbackIso b (t.Label j)
  let α := (s.setCrossIso t e q i j a b ha hb).hom.val
  change (Scheme.Modules.pullback q).map m.hom ≫
      (t.descendedTestIso q j b hb).hom.hom =
    (s.descendedTestIso q i a ha).hom.hom ≫ (A.hom ≫ splitSetFreeModuleMap Y α ≫ B.inv) at h
  change (Scheme.Modules.pullback q).map m.hom ≫
      ((t.descendedTestIso q j b hb).hom.hom ≫ B.hom) =
    ((s.descendedTestIso q i a ha).hom.hom ≫ A.hom) ≫ splitSetFreeModuleMap Y α
  rw [← Category.assoc, h]
  simp only [Category.assoc (obj := Y.Modules), B.inv_hom_id,
    Category.comp_id (obj := Y.Modules)]

/-- Transport along an equality of base morphisms followed by the new linear chart
reading equals the original chart reading. -/
theorem FppfSetSplitting.linearTestIso_congr_base {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) {Y : Scheme.{u}}
    {q q' : Y ⟶ T} (h : q = q') (i : s.cover.I₀) (a : Y ⟶ s.cover.X i)
    (ha : a ≫ s.cover.f i = q) (ha' : a ≫ s.cover.f i = q') :
    (Scheme.Modules.pullbackCongr h).hom.app s.descendedModule.obj ≫
        (s.linearTestIso q' i a ha').hom = (s.linearTestIso q i a ha).hom := by
  subst q'
  exact Category.id_comp _

/-- Equal morphisms into a splitting chart give equal linear chart isomorphisms,
including the proofs that they lie over the fixed base morphism. -/
theorem FppfSetSplitting.linearTestIso_congr_leg {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) {a a' : Y ⟶ s.cover.X i} (h : a = a')
    (ha : a ≫ s.cover.f i = q) (ha' : a' ≫ s.cover.f i = q) :
    s.linearTestIso q i a ha = s.linearTestIso q i a' ha' := by
  subst a'
  rfl

/-- A test over a pulled-back chart projects to a test over the composite base map.
Using this same witness in the chart readings keeps the kernel from unfolding their pullback maps
when it checks that the readings agree. -/
theorem FppfSetSplitting.projectedLeg_comp {T T' Y : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) (q : Y ⟶ T') (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (a ≫ s.cover.pullbackHom f i) ≫ s.cover.f i = q ≫ f := by
  rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha]

/-- Map a test reading through base change and the final change of descent datum. -/
private theorem map_baseChange_reading {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f} {E : F.DescentData g}
    (e : (F.toDescentData f).obj M ≅ D)
    (k : (Pseudofunctor.DescentData.pullFunctor F (α := id) w).obj D ≅ E)
    {Y : C} (q : Y ⟶ S') (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q)
    (har : (a ≫ r i) ≫ f i = q ≫ p)
    {A : F.obj (.mk (op Y))}
    (m : (F.map q.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M) ⟶ A)
    (t : A ⟶ (F.map a.op.toLoc).toFunctor.obj (E.obj i))
    (h : m ≫ t = (descentTestIso F
      (((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F (α := id) w).app M).symm ≪≫
        (Pseudofunctor.DescentData.pullFunctor F (α := id) w).mapIso e ≪≫ k) q i a ha).hom)
    {V : Type*} [Category V] (G : F.obj (.mk (op Y)) ⥤ V) :
    G.map m ≫ G.map t =
      (G.map ((F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M) ≫
        G.map (descentTestIso F e (q ≫ p) i (a ≫ r i) har).hom ≫
        G.map ((F.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
          (D.obj i))) ≫ G.map ((F.map a.op.toLoc).toFunctor.map (k.hom.hom i)) := by
  rw [← CategoryTheory.Functor.map_comp, h, ← Iso.trans_assoc, descentTestIso_postcomp]
  change G.map ((descentTestIso F (descentPullbackComparison F w e) q i a ha).hom ≫ _) = _
  rw [descentTestIso_baseChange]
  simp only [CategoryTheory.Functor.map_comp]

/-- Appending compatible free-module coordinate comparisons to a readout identity
gives equality between the resulting target reading and the transported source reading. -/
private theorem readout_with_free_comparison {C : Type*} [Category C]
    {A B L R S P V : C} (m : A ⟶ B) (tN : B ⟶ L) (hM : A ⟶ R)
    (tM : R ⟶ S) (d : S ⟶ P) (v : P ⟶ L) (e : L ⟶ V) (k : S ⟶ V)
    (tn : B ⟶ V) (tm : R ⟶ V)
    (hm : m ≫ tN = (hM ≫ tM ≫ d) ≫ v) (hk : k = d ≫ v ≫ e)
    (hn : tn = tN ≫ e) (ht : tm = tM ≫ k) : m ≫ tn = hM ≫ tm := by
  rw [hn, ht, ← Category.assoc, hm, hk]
  simp only [Category.assoc]

/-- Replacing the four indicated arrows by equal arrows preserves the readout
identity and its order of composition. -/
private theorem readout_change_arrows {C : Type*} [Category C]
    {A B L R S P : C} (a a' : A ⟶ B) (b : B ⟶ L) (c c' : A ⟶ R)
    (d : R ⟶ S) (e e' : S ⟶ P) (f f' : P ⟶ L)
    (h : a ≫ b = (c ≫ d ≫ e) ≫ f)
    (ha : a = a') (hc : c = c') (he : e = e') (hf : f = f') :
    a' ≫ b = (c' ≫ d ≫ e') ≫ f' := by
  subst a'
  subst c'
  subst e'
  subst f'
  exact h

/-- Reading the descended pullback in a pulled chart equals the module composition
map followed by the original chart reading along the projected chart leg. -/
theorem FppfSetSplitting.descendedPullbackIso_linearTest {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T)
    {Y : Scheme.{u}} (q : Y ⟶ T') (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (Scheme.Modules.pullback q).map (s.descendedPullbackIso f).hom.hom ≫
        ((s.pullback f).linearTestIso q i a ha).hom =
      (Scheme.Modules.pullbackComp q f).hom.app s.descendedModule.obj ≫
        (s.linearTestIso (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
          (s.projectedLeg_comp f q i a ha)).hom := by
  let hi := s.cover.pullbackHom f i
  let hc := s.projectedLeg_comp f q i a ha
  let G : Q.obj (.mk (op Y)) ⥤ Y.Modules := ObjectProperty.ι _
  let m := (s.descendedPullbackIso f).hom
  let tN := ((s.pullback f).descendedTestIso q i a ha).hom
  let k := (s.moduleDescentPullbackIso f).hom.hom i
  have hraw := map_baseChange_reading Q (s.cover.pullbackHom_map f) s.descendedModuleComparison
    (s.moduleDescentPullbackIso f) q i a ha hc ((Q.map q.op.toLoc).toFunctor.map m) tN
    (s.descendedPullbackIso_test f q i a ha) G
  have hlast := (qcPullbackMap_ι a k).trans
    (congrArg ((Scheme.Modules.pullback a).map) (moduleDescentPullbackIso_ι_component s f i))
  have hmodule := readout_change_arrows _ ((Scheme.Modules.pullback q).map m.hom) _
    _ ((Scheme.Modules.pullbackComp q f).hom.app s.descendedModule.obj) _
    _ ((Scheme.Modules.pullbackComp a hi).inv.app (splitFreeModule (s.cover.X i) (s.Label i)))
    _ ((Scheme.Modules.pullback a).map (splitFreeModulePullbackIso hi (s.Label i)).hom)
    hraw (qcPullbackMap_ι q m) (qcMapComp'_inv_ι f q s.descendedModule)
    (qcMapComp'_hom_ι hi a (s.moduleDescentData.obj i)) hlast
  exact readout_with_free_comparison _ _ _ _ _ _
    (splitFreeModulePullbackIso a (s.Label i)).hom
    (splitFreeModulePullbackIso (a ≫ hi) (s.Label i)).hom _ _ hmodule
    (splitFreeModulePullbackIso_comp_inv hi a (s.Label i))
    ((s.pullback f).linearTestIso_hom q i a ha)
    (s.linearTestIso_hom (q ≫ f) i (a ≫ hi) hc)


/-- The forward pullback comparison for a split set sheaf acts as the identity
on its underlying split set presheaf. -/
private theorem splitSetPB_hom_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).hom.val = 𝟙 (splitSetPresheaf T' X) := rfl

/-- The set-sheaf reading on a pulled chart equals the slice-site composition
comparison followed by the original reading along the projected chart leg. -/
theorem FppfSetSplitting.pullback_onTest {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T)
    {Y : Scheme.{u}} (q : Y ⟶ T') (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    ((s.pullback f).onTest q i a ha).hom.val =
      ((fppfTopology.overMapPullbackComp (Type u) q f).app D).hom.val ≫
        (s.onTest (q ≫ f) i (a ≫ s.cover.pullbackHom f i)
          (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])).hom.val := by
  ext Z x
  dsimp [FppfSetSplitting.onTest, fppfSetSplittingPullback, FppfSetSplitting.pullback]
  simp only [GrothendieckTopology.overMapPullbackComp_inv_app_val_app,
    GrothendieckTopology.overMapPullbackComp_hom_app_val_app,
    splitSetPB_hom_val, CategoryTheory.Functor.sheafPushforwardContinuous_obj_val_map,
    ← FunctorToTypes.map_comp_apply, ← op_comp]
  rfl

/-- The set-sheaf pullback transport for equal base morphisms followed by the new
chart reading equals the original reading. -/
theorem FppfSetSplitting.onTest_congr_base {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) {Y : Scheme.{u}}
    {q q' : Y ⟶ T} (h : q = q') (i : s.cover.I₀) (a : Y ⟶ s.cover.X i)
    (ha : a ≫ s.cover.f i = q) (ha' : a ≫ s.cover.f i = q') :
    ((fppfTopology.overMapPullbackCongr (Type u) h).app D).hom ≫
        (s.onTest q' i a ha').hom = (s.onTest q i a ha).hom := by
  subst q'
  rw [GrothendieckTopology.overMapPullbackCongr_eq_eqToIso]
  exact Category.id_comp _

/-- Equal chart legs over a fixed base morphism give equal set-sheaf test
isomorphisms, including their factorization proofs. -/
theorem FppfSetSplitting.onTest_congr_leg {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) {a a' : Y ⟶ s.cover.X i} (h : a = a')
    (ha : a ≫ s.cover.f i = q) (ha' : a' ≫ s.cover.f i = q) :
    s.onTest q i a ha = s.onTest q i a' ha' := by
  subst a'
  rfl


/-- Descending the identity isomorphism of a set sheaf between two splittings
agrees with the canonical change-of-splitting isomorphism. -/
theorem FppfSetSplitting.descendedIso_refl_eq_change {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s t : FppfSetSplitting D) :
    s.descendedIso t (Iso.refl D) = s.changeSplitting t := by
  apply Iso.ext
  let cover := fppfCommonCover s.cover t.cover
  let r := fppfCommonCoverFst s.cover t.cover
  let r' := fppfCommonCoverSnd s.cover t.cover
  apply fppfModule_hom_ext cover
  intro z
  exact (cancel_mono (t.descendedTestIso (cover.f z) (r'.s₀ z) (r'.h₀ z) (r'.w₀ z)).hom).1
    ((s.descendedIso_test t (Iso.refl D) (cover.f z) (r.s₀ z) (r'.s₀ z)
      (r.h₀ z) (r'.h₀ z) (r.w₀ z) (r'.w₀ z)).trans
    (s.changeSplitting_test t (cover.f z) (r.s₀ z) (r'.s₀ z)
      (r.h₀ z) (r'.h₀ z) (r.w₀ z) (r'.w₀ z)).symm)

/-- The canonical free-module pullback isomorphism is the underlying descended
pullback followed by descent of the identity to the chosen splitting of the pulled sheaf. -/
theorem freeFppfSetModulePullbackIso_eq_descendedIso {T T' : Scheme.{u}}
    (D : FppfSetCarrier T) (hD : D.IsLocallySplit) (f : T' ⟶ T) :
    freeFppfSetModulePullbackIso D hD f =
      (ObjectProperty.ι _).mapIso
        ((D.splitting hD).descendedPullbackIso f ≪≫
          ((D.splitting hD).pullback f).descendedIso
            (FppfSetCarrier.splitting ((fppfTopology.overMapPullback (Type u) f).obj D)
              (hD.pullback f)) (Iso.refl _)) := by
  let s := D.splitting hD
  let t := FppfSetCarrier.splitting ((fppfTopology.overMapPullback (Type u) f).obj D)
    (hD.pullback f)
  change (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f ≪≫ (s.pullback f).changeSplitting t) =
    (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f ≪≫
      (s.pullback f).descendedIso t (Iso.refl _))
  exact congrArg ((ObjectProperty.ι _).mapIso)
    (congrArg (s.descendedPullbackIso f ≪≫ ·)
      ((s.pullback f).descendedIso_refl_eq_change t).symm)


end SHIGURE.StackQuantities
