import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleFunctoriality
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Local pullback comparisons for free modules on locally split fppf set sheaves -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- The scheme-indexed pseudofunctor of quasi-coherent modules and their pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The component of three composed descent-data isomorphisms is the composite of
their forward component maps, in the same order. -/
private theorem datumIso_chain_component {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {A B D E : F.DescentData f} (a : A ≅ B) (b : B ≅ D) (c : D ≅ E) (i : ι) :
    (a ≪≫ b ≪≫ c).hom.hom i = a.hom.hom i ≫ b.hom.hom i ≫ c.hom.hom i := rfl

/-- Applying a functor to a component of three composed descent-data isomorphisms
gives the composite of the three mapped forward components. -/
private theorem datumIso_chain_map_component {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {A B D E : F.DescentData f} (a : A ≅ B) (b : B ≅ D) (c : D ≅ E) (i : ι)
    {V : Type*} [Category V] (G : F.obj (.mk (op (X i))) ⥤ V) :
    G.map ((a ≪≫ b ≪≫ c).hom.hom i) =
      G.map (a.hom.hom i) ≫ G.map (b.hom.hom i) ≫ G.map (c.hom.hom i) := by
  rw [datumIso_chain_component, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- The inverse descent/base-change comparison has, after applying `G`, the forward
commutative-square comparison as its component over each pulled chart. -/
private theorem descentComparison_inv_map_component {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    (M : F.obj (.mk (op S))) (i : ι) {V : Type*} [Category V]
    (G : F.obj (.mk (op (X' i))) ⥤ V) :
    G.map (((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F
      (α := id) w).app M).inv.hom i) =
      G.map ((F.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M) := rfl

/-- On a pulled chart, mapping a descent-data morphism and then applying `G` is
the same as pulling back its original component and applying `G`. -/
private theorem descentBaseChange_map_map_component {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {A B : F.DescentData f} (m : A ⟶ B) (i : ι) {V : Type*} [Category V]
    (G : F.obj (.mk (op (X' i))) ⥤ V) :
    G.map (((Pseudofunctor.DescentData.pullFunctor F (α := id) w).map m).hom i) =
      ((F.map (r i).op.toLoc).toFunctor ⋙ G).map (m.hom i) := rfl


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


/-- On each pulled fppf chart, the inverse descent comparison becomes the forward
commutative-square comparison after forgetting quasi-coherence. -/
private theorem fppfComparisonBaseChange_inv_ι_component {T T' : Scheme.{u}}
    (cover : FppfCover.{u,u} T) (f : T' ⟶ T) (M : Q.obj (.mk (op T))) (i : cover.I₀) :
    (ObjectProperty.ι _).map (((fppfComparisonBaseChange cover f).app M).inv.hom i) =
      (ObjectProperty.ι _).map
        ((Q.isoMapOfCommSq (CommSq.mk (cover.pullbackHom_map f i)).op.toLoc).hom.toNatTrans.app M) :=
  descentComparison_inv_map_component Q (cover.pullbackHom_map f) M i (ObjectProperty.ι _)

/-- The underlying component of a base-changed descent morphism is the ordinary
module pullback of its component along the chart projection. -/
private theorem fppfDescentBaseChange_map_ι_component {T T' : Scheme.{u}}
    (cover : FppfCover.{u,u} T) (f : T' ⟶ T)
    {A B : FppfModuleDescentData cover} (m : A ⟶ B) (i : cover.I₀) :
    (ObjectProperty.ι _).map (((fppfDescentBaseChange cover f).map m).hom i) =
      (Scheme.Modules.pullback (cover.pullbackHom f i)).map
        ((ObjectProperty.ι _).map (m.hom i)) :=
  descentBaseChange_map_map_component Q (cover.pullbackHom_map f) m i (ObjectProperty.ι _)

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




/-- The underlying comparison on a pulled chart factors through the square
comparison, the pulled descended chart reading, and the split free-module pullback map. -/
private theorem FppfSetSplitting.descendedPullbackComparison_ι_component
    {T T' : Scheme.{u}} {D : FppfSetCarrier T} (s : FppfSetSplitting D)
    (f : T' ⟶ T) (i : s.cover.I₀) :
    (ObjectProperty.ι _).map ((s.descendedPullbackComparison f).hom.hom i) =
      ((ObjectProperty.ι _).map
        ((Q.isoMapOfCommSq (CommSq.mk (s.cover.pullbackHom_map f i)).op.toLoc).hom.toNatTrans.app
          s.descendedModule) ≫
        (Scheme.Modules.pullback (s.cover.pullbackHom f i)).map
          ((ObjectProperty.ι _).map (s.descendedModuleComparison.hom.hom i))) ≫
        (splitFreeModulePullbackIso (s.cover.pullbackHom f i) (s.Label i)).hom := by
  have h := datumIso_chain_map_component (F := Q) (f := (s.cover.pullback₁ f).f)
    (((fppfComparisonBaseChange s.cover f).app s.descendedModule).symm)
    ((fppfDescentBaseChange s.cover f).mapIso s.descendedModuleComparison)
    (s.moduleDescentPullbackIso f) i (ObjectProperty.ι _)
  conv_rhs at h =>
    rw [Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      fppfComparisonBaseChange_inv_ι_component s.cover f s.descendedModule i,
      fppfDescentBaseChange_map_ι_component s.cover f s.descendedModuleComparison.hom i]
  rw [moduleDescentPullbackIso_ι_component] at h
  exact h.trans (Category.assoc _ _ _).symm


/-- A chart reading after base change can be rewritten using the inverse base/test
composition constraint, the original chart reading, and the chart-leg composition constraint. -/
private theorem rawTestComponent_baseChange {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' X X' Y : C}
    (f : X ⟶ S) (p : S' ⟶ S) (g : X' ⟶ S') (r : X' ⟶ X)
    (w : r ≫ f = g ≫ p) (q : Y ⟶ S') (a : Y ⟶ X') (ha : a ≫ g = q)
    (M : F.obj (.mk (op S))) (L : F.obj (.mk (op X)))
    (c : (F.map f.op.toLoc).toFunctor.obj M ⟶ L) :
    (F.mapComp' g.op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app
          ((F.map p.op.toLoc).toFunctor.obj M) ≫
      (F.map a.op.toLoc).toFunctor.map
        ((F.isoMapOfCommSq (CommSq.mk w).op.toLoc).hom.toNatTrans.app M ≫
          (F.map r.op.toLoc).toFunctor.map c) =
    (F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
      (F.mapComp' f.op.toLoc (a ≫ r).op.toLoc (q ≫ p).op.toLoc
        (congrArg (fun k : Y ⟶ S => k.op.toLoc)
          (show (a ≫ r) ≫ f = q ≫ p by rw [Category.assoc, w, ← Category.assoc, ha]))).hom.toNatTrans.app M ≫
      (F.map (a ≫ r).op.toLoc).toFunctor.map c ≫
      (F.mapComp' r.op.toLoc a.op.toLoc (a ≫ r).op.toLoc rfl).hom.toNatTrans.app L := by
  have hrf : p.op.toLoc ≫ g.op.toLoc = (r ≫ f).op.toLoc :=
    congrArg (fun k => k.op.toLoc) w.symm
  have htotal : (a ≫ r) ≫ f = q ≫ p := by
    rw [Category.assoc, w, ← Category.assoc, ha]
  have htotal' : (r ≫ f).op.toLoc ≫ a.op.toLoc = (q ≫ p).op.toLoc := by
    change (a ≫ (r ≫ f)).op.toLoc = (q ≫ p).op.toLoc
    rw [← Category.assoc, htotal]
  have h₁ := F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app
    p.op.toLoc g.op.toLoc a.op.toLoc (r ≫ f).op.toLoc q.op.toLoc (q ≫ p).op.toLoc
    hrf (congrArg (fun k => k.op.toLoc) ha) rfl M
  have h₂ := F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app
    f.op.toLoc r.op.toLoc a.op.toLoc (r ≫ f).op.toLoc (a ≫ r).op.toLoc (q ≫ p).op.toLoc
    rfl rfl htotal' M
  rw [F.isoMapOfCommSq_eq _ (r ≫ f).op.toLoc hrf]
  simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((F.mapComp' g.op.toLoc a.op.toLoc q.op.toLoc _).hom.toNatTrans.app _), ← h₁]
  simp only [Category.assoc]
  rw [← Category.assoc
    ((F.mapComp' (r ≫ f).op.toLoc a.op.toLoc (q ≫ p).op.toLoc _).hom.toNatTrans.app _), h₂]
  simp only [Category.assoc]
  rw [← F.mapComp'_hom_naturality r.op.toLoc a.op.toLoc (a ≫ r).op.toLoc rfl c]


/-- Applying a functor to the base-change chart-reading identity yields the same
factorization into mapped composition constraints and the mapped original reading. -/
private theorem rawTestComponent_baseChange_map {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' X X' Y : C}
    (f : X ⟶ S) (p : S' ⟶ S) (g : X' ⟶ S') (r : X' ⟶ X)
    (w : r ≫ f = g ≫ p) (q : Y ⟶ S') (a : Y ⟶ X') (ha : a ≫ g = q)
    (M : F.obj (.mk (op S))) (L : F.obj (.mk (op X)))
    (c : (F.map f.op.toLoc).toFunctor.obj M ⟶ L)
    {V : Type*} [Category V] (G : F.obj (.mk (op Y)) ⥤ V) :
    G.map ((F.mapComp' g.op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app
          ((F.map p.op.toLoc).toFunctor.obj M)) ≫
      G.map ((F.map a.op.toLoc).toFunctor.map
        ((F.isoMapOfCommSq (CommSq.mk w).op.toLoc).hom.toNatTrans.app M ≫
          (F.map r.op.toLoc).toFunctor.map c)) =
    G.map ((F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M) ≫
      G.map ((F.mapComp' f.op.toLoc (a ≫ r).op.toLoc (q ≫ p).op.toLoc
        (congrArg (fun k : Y ⟶ S => k.op.toLoc)
          (show (a ≫ r) ≫ f = q ≫ p by rw [Category.assoc, w, ← Category.assoc, ha]))).hom.toNatTrans.app M) ≫
      G.map ((F.map (a ≫ r).op.toLoc).toFunctor.map c) ≫
      G.map ((F.mapComp' r.op.toLoc a.op.toLoc (a ≫ r).op.toLoc rfl).hom.toNatTrans.app L) := by
  have h := congrArg G.map (rawTestComponent_baseChange F f p g r w q a ha M L c)
  simpa only [CategoryTheory.Functor.map_comp] using h

/-- A mapped morphism factored through two specified component maps is also
factored through the images of arrows identified with those component maps. -/
private theorem mapped_chain_of_component {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) {A B E Z : C} (m : A ⟶ Z) (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ Z)
    (v : G.obj B ⟶ G.obj E) (w : G.obj E ⟶ G.obj Z)
    (h : G.map m = (G.map a ≫ v) ≫ w) (hb : G.map b = v) (hc : G.map c = w) :
    G.map m = (G.map a ≫ G.map b) ≫ G.map c := by
  simpa only [hb, hc] using h

/-- A three-arrow factorization detected after `G` also holds after `F` and `H`
when their composite is naturally isomorphic to `G` followed by `J`. -/
private theorem functor_transport_component {C D E K : Type*}
    [Category C] [Category D] [Category E] [Category K]
    (F : C ⥤ D) (G : C ⥤ E) (H : D ⥤ K) (J : E ⥤ K)
    (comm : F ⋙ H ≅ G ⋙ J)
    {A B V Z : C} (m : A ⟶ Z) (a : A ⟶ B) (b : B ⟶ V) (c : V ⟶ Z)
    (h : G.map m = (G.map a ≫ G.map b) ≫ G.map c) :
    H.map (F.map m) = H.map (F.map (a ≫ b)) ≫ H.map (F.map c) := by
  have h' : (G ⋙ J).map m = (G ⋙ J).map ((a ≫ b) ≫ c) := by
    change J.map (G.map m) = J.map (G.map ((a ≫ b) ≫ c))
    exact congrArg J.map (by simpa only [CategoryTheory.Functor.map_comp] using h)
  change (F ⋙ H).map m = (F ⋙ H).map (a ≫ b) ≫ (F ⋙ H).map c
  rw [← CategoryTheory.Functor.map_comp]
  apply (cancel_mono (comm.hom.app Z)).1
  rw [comm.hom.naturality, comm.hom.naturality, h']

/-- A factorization of the mapped chart component extends to the test isomorphism
by prepending its pseudofunctor composition constraint. -/
private theorem descentTestIso_map_of_component {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q)
    {V : Type*} [Category V] (G : F.obj (.mk (op Y)) ⥤ V)
    {Z : V} (u : G.obj ((F.map a.op.toLoc).toFunctor.obj
      ((F.map (f i).op.toLoc).toFunctor.obj M)) ⟶ Z)
    (v : Z ⟶ G.obj ((F.map a.op.toLoc).toFunctor.obj (D.obj i)))
    (h : G.map ((F.map a.op.toLoc).toFunctor.map (e.hom.hom i)) = u ≫ v) :
    G.map (descentTestIso F e q i a ha).hom =
      (G.map ((F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M) ≫ u) ≫ v := by
  rw [descentTestIso_hom, CategoryTheory.Functor.map_comp, h]
  exact (Category.assoc _ _ _).symm


/-- A functor sends an equality expressing a two-arrow composite to the equality
of the composite of the two mapped arrows with the mapped result. -/
private theorem map_equality_comp {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ D)
    (h : a ≫ b = c) : F.map a ≫ F.map b = F.map c := by
  rw [← CategoryTheory.Functor.map_comp, h]

/-- A functor expands an arrow known to equal a two-arrow composite into the
composite of the two mapped arrows. -/
private theorem map_equality_of_comp {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {A B D : C} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ D)
    (h : c = a ≫ b) : F.map c = F.map a ≫ F.map b := by
  rw [h, CategoryTheory.Functor.map_comp]

/-- Substituting the comparison and chart-reading factorizations rewrites the
target reading of `m` through the source reading and the remaining comparison maps. -/
private theorem mapped_readout_chase {C : Type*} [Category C]
    {A B L P Q R S V : C} (m : A ⟶ B) (tN : B ⟶ L) (c : A ⟶ P)
    (u : P ⟶ Q) (v : Q ⟶ L) (hM : A ⟶ R)
    (x : R ⟶ S) (y : S ⟶ V) (tM : R ⟶ V) (hL : V ⟶ Q) (z : A ⟶ L)
    (hm : m ≫ tN = z) (hz : z = (c ≫ u) ≫ v)
    (hb : c ≫ u = hM ≫ x ≫ y ≫ hL) (ht : tM = x ≫ y) :
    m ≫ tN = (hM ≫ tM ≫ hL) ≫ v := by
  rw [hm, hz, hb, ← Category.assoc x y hL, ← ht]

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

/-- The underlying test reading for the pulled descent comparison factors into
the test composition constraint, the pulled square/chart comparison, and the pulled free comparison. -/
private theorem FppfSetSplitting.descendedPullbackComparison_map_test_hom
    {T T' : Scheme.{u}} {D : FppfSetCarrier T} (s : FppfSetSplitting D)
    (f : T' ⟶ T) {Y : Scheme.{u}} (q : Y ⟶ T') (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (ObjectProperty.ι _).map (descentTestIso Q (s.descendedPullbackComparison f) q i a ha).hom =
      ((ObjectProperty.ι _).map
        ((Q.mapComp' ((s.cover.pullback₁ f).f i).op.toLoc a.op.toLoc q.op.toLoc
          (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app
            ((Q.map f.op.toLoc).toFunctor.obj s.descendedModule)) ≫
        (ObjectProperty.ι _).map ((Q.map a.op.toLoc).toFunctor.map
          ((Q.isoMapOfCommSq (CommSq.mk (s.cover.pullbackHom_map f i)).op.toLoc).hom.toNatTrans.app
            s.descendedModule ≫
            (Q.map (s.cover.pullbackHom f i).op.toLoc).toFunctor.map
              (s.descendedModuleComparison.hom.hom i)))) ≫
        (ObjectProperty.ι _).map ((Q.map a.op.toLoc).toFunctor.map
          ((s.moduleDescentPullbackIso f).hom.hom i)) := by
  let G : Q.obj (.mk (op ((s.cover.pullback₁ f).X i))) ⥤
      ((s.cover.pullback₁ f).X i).Modules := ObjectProperty.ι _
  let H : Q.obj (.mk (op Y)) ⥤ Y.Modules := ObjectProperty.ι _
  let sq := (Q.isoMapOfCommSq (CommSq.mk (s.cover.pullbackHom_map f i)).op.toLoc).hom.toNatTrans.app
    s.descendedModule
  let vec := (Q.map (s.cover.pullbackHom f i).op.toLoc).toFunctor.map
    (s.descendedModuleComparison.hom.hom i)
  let k := (s.moduleDescentPullbackIso f).hom.hom i
  have hd := mapped_chain_of_component G ((s.descendedPullbackComparison f).hom.hom i)
    sq vec k
    ((Scheme.Modules.pullback (s.cover.pullbackHom f i)).map
      ((ObjectProperty.ι _).map (s.descendedModuleComparison.hom.hom i)))
    (splitFreeModulePullbackIso (s.cover.pullbackHom f i) (s.Label i)).hom
    (s.descendedPullbackComparison_ι_component f i)
    (qcPullbackMap_ι (s.cover.pullbackHom f i) (s.descendedModuleComparison.hom.hom i))
    (moduleDescentPullbackIso_ι_component s f i)
  let comm : (Q.map a.op.toLoc).toFunctor ⋙ H ≅ G ⋙ Scheme.Modules.pullback a :=
    NatIso.ofComponents (fun M => Iso.refl _)
      (fun m => by simpa only [Category.id_comp, Category.comp_id] using qcPullbackMap_ι a m)
  have h := functor_transport_component (Q.map a.op.toLoc).toFunctor G H
    (Scheme.Modules.pullback a) comm
    ((s.descendedPullbackComparison f).hom.hom i) sq vec k hd
  exact descentTestIso_map_of_component Q (s.descendedPullbackComparison f) q i a ha H
    (H.map ((Q.map a.op.toLoc).toFunctor.map (sq ≫ vec)))
    (H.map ((Q.map a.op.toLoc).toFunctor.map k)) h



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
          (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])).hom := by
  let hi := s.cover.pullbackHom f i
  have hc : (a ≫ hi) ≫ s.cover.f i = q ≫ f := by
    rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha]
  let G : Q.obj (.mk (op Y)) ⥤ Y.Modules := ObjectProperty.ι _
  have hPBtest := s.descendedPullbackIso_test f q i a ha
  generalize he : (s.descendedPullbackIso f).hom = m at hPBtest ⊢
  let tN := ((s.pullback f).descendedTestIso q i a ha).hom
  let tM := (s.descendedTestIso (q ≫ f) i (a ≫ hi) hc).hom
  let c := (Q.mapComp' ((s.cover.pullback₁ f).f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app
      ((Q.map f.op.toLoc).toFunctor.obj s.descendedModule)
  let sq := (Q.isoMapOfCommSq (CommSq.mk (s.cover.pullbackHom_map f i)).op.toLoc).hom.toNatTrans.app
    s.descendedModule
  let vec := (Q.map hi.op.toLoc).toFunctor.map (s.descendedModuleComparison.hom.hom i)
  let k := (s.moduleDescentPullbackIso f).hom.hom i
  let cM := (Q.mapComp' (s.cover.f i).op.toLoc (a ≫ hi).op.toLoc (q ≫ f).op.toLoc
    (congrArg (fun z : Y ⟶ T => z.op.toLoc) hc)).hom.toNatTrans.app s.descendedModule
  let vM := (Q.map (a ≫ hi).op.toLoc).toFunctor.map (s.descendedModuleComparison.hom.hom i)
  let cinv := (Q.mapComp' f.op.toLoc q.op.toLoc (q ≫ f).op.toLoc rfl).inv.toNatTrans.app
    s.descendedModule
  let d := (Q.mapComp' hi.op.toLoc a.op.toLoc (a ≫ hi).op.toLoc rfl).hom.toNatTrans.app
    (s.moduleDescentData.obj i)
  have hm := map_equality_comp G ((Q.map q.op.toLoc).toFunctor.map m) tN
    (descentTestIso Q (s.descendedPullbackComparison f) q i a ha).hom
    hPBtest
  have ht := map_equality_of_comp G cM vM tM
    (s.descendedTestIso_hom (q ≫ f) i (a ≫ hi) hc)
  have hb := rawTestComponent_baseChange_map Q (s.cover.f i) f
    ((s.cover.pullback₁ f).f i) hi (s.cover.pullbackHom_map f i) q a ha
    s.descendedModule (s.moduleDescentData.obj i) (s.descendedModuleComparison.hom.hom i) G
  have hraw := mapped_readout_chase
    (G.map ((Q.map q.op.toLoc).toFunctor.map m)) (G.map tN) (G.map c)
    (G.map ((Q.map a.op.toLoc).toFunctor.map (sq ≫ vec)))
    (G.map ((Q.map a.op.toLoc).toFunctor.map k)) (G.map cinv)
    (G.map cM) (G.map vM) (G.map tM) (G.map d)
    (G.map (descentTestIso Q (s.descendedPullbackComparison f) q i a ha).hom)
    hm (s.descendedPullbackComparison_map_test_hom f q i a ha) hb ht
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
