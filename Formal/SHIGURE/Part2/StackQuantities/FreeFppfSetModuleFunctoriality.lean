import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleComparisons

/-! # Functorial comparisons for free modules on fppf set sheaves -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- The pseudofunctor of quasi-coherent modules used for descent and
pullback comparisons in this file. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Read a descended object at any test factoring through one of its charts. -/
def descentTestIso {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (F.map q.op.toLoc).toFunctor.obj M ≅ (F.map a.op.toLoc).toFunctor.obj (D.obj i) :=
  (Cat.Hom.toNatIso (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))).app M ≪≫
      (F.map a.op.toLoc).toFunctor.mapIso ((descentEvaluation F f i).mapIso e)

/-- The forward test comparison first splits pullback along the chart
factorization, then pulls back the chart component of the descent isomorphism. -/
theorem descentTestIso_hom {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (descentTestIso F e q i a ha).hom =
      (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M ≫
        (F.map a.op.toLoc).toFunctor.map (e.hom.hom i) := rfl

/-- The chart readings satisfy the actual descent transition maps. -/
theorem descentTestIso_transition {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i j : ι) (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (descentTestIso F e q i a ha).hom ≫ D.hom q a b ha hb =
      (descentTestIso F e q j b hb).hom := by
  dsimp only [descentTestIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    descentEvaluation, Iso.app, Cat.Hom.toNatIso]
  rw [Category.assoc, e.hom.comm q a b ha hb]
  dsimp only [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
  let c := Cat.Hom.toNatIso (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))
  have h : (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
      (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M ≫
      (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).inv.toNatTrans.app M = 𝟙 _ :=
    c.hom_inv_id_app M
  simp only [← Category.assoc, h, Category.id_comp]

/-- A global arrow is determined by its chart readings on an fppf cover. -/
theorem fppfModule_hom_ext {T : Scheme.{u}} (cover : FppfCover.{u,u} T)
    {M N : Q.obj (.mk (op T))} {a b : M ⟶ N}
    (h : ∀ i, (Q.map (cover.f i).op.toLoc).toFunctor.map a =
      (Q.map (cover.f i).op.toLoc).toFunctor.map b) : a = b := by
  apply (fppfModuleComparison_fullyFaithful cover).map_injective
  exact Pseudofunctor.DescentData.hom_ext h

/-- Pull a comparison between descended objects to an arbitrary test. -/
theorem descentTestIso_naturality {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M N : F.obj (.mk (op S))} {D : F.DescentData f}
    (eM : (F.toDescentData f).obj M ≅ D)
    (eN : (F.toDescentData f).obj N ≅ D) (m : M ⟶ N)
    (hm : ∀ i, (F.map (f i).op.toLoc).toFunctor.map m ≫ eN.hom.hom i = eM.hom.hom i)
    {Y : C} (q : Y ⟶ S) (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (F.map q.op.toLoc).toFunctor.map m ≫ (descentTestIso F eN q i a ha).hom =
      (descentTestIso F eM q i a ha).hom := by
  dsimp only [descentTestIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    descentEvaluation, Iso.app, Cat.Hom.toNatIso]
  rw [← Category.assoc, (F.mapComp' (f i).op.toLoc a.op.toLoc
    q.op.toLoc (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.naturality m]
  rw [Category.assoc]
  change (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc _).hom.toNatTrans.app M ≫
      (F.map a.op.toLoc).toFunctor.map ((F.map (f i).op.toLoc).toFunctor.map m) ≫
        (F.map a.op.toLoc).toFunctor.map (eN.hom.hom i) = _
  rw [← CategoryTheory.Functor.map_comp, hm i]

/-- On a left chart, the isomorphism from descent on the joined cover to
descent on the left cover identifies their chart readings. -/
theorem FppfSetSplitting.sumLeftIso_local {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) (i : s.cover.I₀) :
    (Q.map (s.cover.f i).op.toLoc).toFunctor.map (s.sumLeftIso t).hom ≫
        s.descendedModuleComparison.hom.hom i =
      (s.sum t).descendedModuleComparison.hom.hom (.inl i) := by
  unfold FppfSetSplitting.sumLeftIso
  change ((fppfModuleComparison s.cover).map
      ((fppfModuleComparison_fullyFaithful s.cover).preimage _)).hom i ≫ _ = _
  rw [(fppfModuleComparison_fullyFaithful s.cover).map_preimage]
  change ((𝟙 _ ≫ (s.sum t).descendedModuleComparison.hom.hom (.inl i) ≫ 𝟙 _) ≫
      s.descendedModuleComparison.inv.hom i) ≫ s.descendedModuleComparison.hom.hom i = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have h := congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m i)
    s.descendedModuleComparison.inv_hom_id
  change s.descendedModuleComparison.inv.hom i ≫
      s.descendedModuleComparison.hom.hom i = 𝟙 _ at h
  rw [h]
  exact Category.comp_id _

/-- On a right chart, the isomorphism from descent on the joined cover to
descent on the right cover identifies their chart readings. -/
theorem FppfSetSplitting.sumRightIso_local {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) (i : t.cover.I₀) :
    (Q.map (t.cover.f i).op.toLoc).toFunctor.map (s.sumRightIso t).hom ≫
        t.descendedModuleComparison.hom.hom i =
      (s.sum t).descendedModuleComparison.hom.hom (.inr i) := by
  unfold FppfSetSplitting.sumRightIso
  change ((fppfModuleComparison t.cover).map
      ((fppfModuleComparison_fullyFaithful t.cover).preimage _)).hom i ≫ _ = _
  rw [(fppfModuleComparison_fullyFaithful t.cover).map_preimage]
  change ((𝟙 _ ≫ (s.sum t).descendedModuleComparison.hom.hom (.inr i) ≫ 𝟙 _) ≫
      t.descendedModuleComparison.inv.hom i) ≫ t.descendedModuleComparison.hom.hom i = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have h := congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m i)
    t.descendedModuleComparison.inv_hom_id
  change t.descendedModuleComparison.inv.hom i ≫
      t.descendedModuleComparison.hom.hom i = 𝟙 _ at h
  rw [h]
  exact Category.comp_id _


/-- A commuting comparison on a chart remains commuting after pullback
to any test factoring through that chart, using naturality of the pseudofunctor
composition comparison. -/
private theorem testComponent_naturality {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S X Y : C}
    (f : X ⟶ S) (q : Y ⟶ S) (a : Y ⟶ X) (ha : a ≫ f = q)
    {M N : F.obj (.mk (op S))} {L : F.obj (.mk (op X))}
    (m : M ⟶ N) (cM : (F.map f.op.toLoc).toFunctor.obj M ⟶ L)
    (cN : (F.map f.op.toLoc).toFunctor.obj N ⟶ L)
    (h : (F.map f.op.toLoc).toFunctor.map m ≫ cN = cM) :
    (F.map q.op.toLoc).toFunctor.map m ≫
        (F.mapComp' f.op.toLoc a.op.toLoc q.op.toLoc
          (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app N ≫
        (F.map a.op.toLoc).toFunctor.map cN =
      (F.mapComp' f.op.toLoc a.op.toLoc q.op.toLoc
          (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M ≫
        (F.map a.op.toLoc).toFunctor.map cM := by
  rw [← Category.assoc, (F.mapComp' f.op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.naturality m, Category.assoc]
  change _ ≫ (F.map a.op.toLoc).toFunctor.map ((F.map f.op.toLoc).toFunctor.map m) ≫
    (F.map a.op.toLoc).toFunctor.map cN = _
  rw [← CategoryTheory.Functor.map_comp, h]

/-- The generated free module read at an arbitrary original chart test. -/

def FppfSetSplitting.descendedTestIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.obj s.descendedModule ≅
      (Q.map a.op.toLoc).toFunctor.obj (s.moduleDescentData.obj i) :=
  descentTestIso Q s.descendedModuleComparison q i a ha


/-- The test reading of the descended module is the composition comparison
for its chart factorization followed by the pulled-back local descent comparison. -/
theorem FppfSetSplitting.descendedTestIso_hom {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.descendedTestIso q i a ha).hom =
      (Q.mapComp' (s.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app s.descendedModule ≫
        (Q.map a.op.toLoc).toFunctor.map (s.descendedModuleComparison.hom.hom i) :=
  descentTestIso_hom Q s.descendedModuleComparison q i a ha


/-- On every test through a left chart, the joined-cover isomorphism
commutes with the readings in that chart. -/
theorem FppfSetSplitting.sumLeftIso_test {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.sumLeftIso t).hom ≫
        (s.descendedTestIso q i a ha).hom =
      ((s.sum t).descendedTestIso q (.inl i) a ha).hom := by
  have h := s.sumLeftIso_local t i
  generalize hm : (s.sumLeftIso t).hom = m at h ⊢
  rw [s.descendedTestIso_hom q i a ha,
    (s.sum t).descendedTestIso_hom q (.inl i) a ha]
  exact testComponent_naturality Q (s.cover.f i) q a ha
    (M := (s.sum t).descendedModule) (N := s.descendedModule)
    (L := s.moduleDescentData.obj i) m
    ((s.sum t).descendedModuleComparison.hom.hom (.inl i))
    (s.descendedModuleComparison.hom.hom i) h


/-- On every test through a right chart, the joined-cover isomorphism
commutes with the readings in that chart. -/
theorem FppfSetSplitting.sumRightIso_test {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : t.cover.I₀) (a : Y ⟶ t.cover.X i) (ha : a ≫ t.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.sumRightIso t).hom ≫
        (t.descendedTestIso q i a ha).hom =
      ((s.sum t).descendedTestIso q (.inr i) a ha).hom := by
  have h := s.sumRightIso_local t i
  generalize hm : (s.sumRightIso t).hom = m at h ⊢
  rw [t.descendedTestIso_hom q i a ha,
    (s.sum t).descendedTestIso_hom q (.inr i) a ha]
  exact testComponent_naturality Q (t.cover.f i) q a ha
    (M := (s.sum t).descendedModule) (N := t.descendedModule)
    (L := t.moduleDescentData.obj i) m
    ((s.sum t).descendedModuleComparison.hom.hom (.inr i))
    (t.descendedModuleComparison.hom.hom i) h

/-- Compare labels from two splittings by returning to the original set
sheaf on the test, applying its given isomorphism, and reading the target labels. -/
def FppfSetSplitting.setCrossIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D')
    {Y : Scheme.{u}} (q : Y ⟶ T) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    splitFppfSet Y (s.Label i) ≅ splitFppfSet Y (t.Label j) :=
  (s.onTest q i a ha).symm ≪≫ (fppfTopology.overMapPullback (Type u) q).mapIso e ≪≫
    t.onTest q j b hb

/-- Cross-comparisons of label sheaves compose according to the original
set-sheaf isomorphisms; the intermediate splitting and its inverse cancel. -/
theorem FppfSetSplitting.setCrossIso_comp {T : Scheme.{u}} {D D' D'' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (v : FppfSetSplitting D'')
    (e : D ≅ D') (e' : D' ≅ D'') {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (j : t.cover.I₀) (k : v.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j) (c : Y ⟶ v.cover.X k)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) (hc : c ≫ v.cover.f k = q) :
    (s.setCrossIso t e q i j a b ha hb).hom ≫ (t.setCrossIso v e' q j k b c hb hc).hom =
      (s.setCrossIso v (e ≪≫ e') q i k a c ha hc).hom := by
  simp only [FppfSetSplitting.setCrossIso, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Compare free chart modules through the actual original set-sheaf map. -/
def FppfSetSplitting.crossIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D')
    {Y : Scheme.{u}} (q : Y ⟶ T) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Q.map a.op.toLoc).toFunctor.obj (s.moduleDescentData.obj i) ≅
      (Q.map b.op.toLoc).toFunctor.obj (t.moduleDescentData.obj j) :=
  ObjectProperty.isoMk _
    (splitFreeModulePullbackIso a (s.Label i) ≪≫
      splitSetFreeModuleIso Y ((sheafToPresheaf _ _).mapIso
        (s.setCrossIso t e q i j a b ha hb)) ≪≫
      (splitFreeModulePullbackIso b (t.Label j)).symm)

/-- Linearized cross-comparisons compose according to the original
set-sheaf isomorphisms, by cancellation of the intermediate free-module
pullback comparison and functoriality of linearization. -/
theorem FppfSetSplitting.crossIso_comp {T : Scheme.{u}} {D D' D'' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (v : FppfSetSplitting D'')
    (e : D ≅ D') (e' : D' ≅ D'') {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (j : t.cover.I₀) (k : v.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j) (c : Y ⟶ v.cover.X k)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) (hc : c ≫ v.cover.f k = q) :
    (s.crossIso t e q i j a b ha hb).hom ≫ (t.crossIso v e' q j k b c hb hc).hom =
      (s.crossIso v (e ≪≫ e') q i k a c ha hc).hom := by
  apply ObjectProperty.hom_ext
  let A := splitFreeModulePullbackIso a (s.Label i)
  let B := splitFreeModulePullbackIso b (t.Label j)
  let C := splitFreeModulePullbackIso c (v.Label k)
  let α := (s.setCrossIso t e q i j a b ha hb).hom.val
  let β := (t.setCrossIso v e' q j k b c hb hc).hom.val
  let γ := (s.setCrossIso v (e ≪≫ e') q i k a c ha hc).hom.val
  have h : α ≫ β = γ := congrArg Sheaf.Hom.val
    (s.setCrossIso_comp t v e e' q i j k a b c ha hb hc)
  change (A.hom ≫ splitSetFreeModuleMap Y α ≫ B.inv) ≫
      (B.hom ≫ splitSetFreeModuleMap Y β ≫ C.inv) =
    A.hom ≫ splitSetFreeModuleMap Y γ ≫ C.inv
  simp only [Category.assoc, B.inv_hom_id_assoc]
  rw [← Category.assoc (splitSetFreeModuleMap Y α), ← splitSetFreeModuleMap_comp, h]

/-- On a common test, changing splitting is read as the module
cross-comparison induced by the identity of the original set sheaf. -/
theorem FppfSetSplitting.changeSplitting_test {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (j : t.cover.I₀) (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.changeSplitting t).hom ≫
        (t.descendedTestIso q j b hb).hom =
      (s.descendedTestIso q i a ha).hom ≫ (s.crossIso t (Iso.refl D) q i j a b ha hb).hom := by
  apply (cancel_epi ((Q.map q.op.toLoc).toFunctor.map (s.sumLeftIso t).hom)).1
  simp only [FppfSetSplitting.changeSplitting, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Q.map q.op.toLoc).toFunctor.map (s.sumLeftIso t).hom),
    ← CategoryTheory.Functor.map_comp, (s.sumLeftIso t).hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [s.sumRightIso_test t q j b hb]
  rw [← Category.assoc, s.sumLeftIso_test t q i a ha]
  have h := descentTestIso_transition Q (s.sum t).descendedModuleComparison q
    (.inl i) (.inr j) a b ha hb
  simpa only [FppfSetSplitting.descendedTestIso] using h.symm

/-- Transport the original chart splittings along an actual set-sheaf isomorphism. -/
def FppfSetSplitting.transport {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (e : D ≅ D') : FppfSetSplitting D' where
  cover := s.cover
  Label := s.Label
  split i := (fppfTopology.overMapPullback (Type u) (s.cover.f i)).mapIso e.symm ≪≫ s.split i

/-- A transported splitting reads a test section by first applying the
pulled-back inverse set-sheaf isomorphism, then using the original splitting. -/
theorem FppfSetSplitting.transport_onTest {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (e : D ≅ D') {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    ((s.transport e).onTest q i a ha).hom =
      ((fppfTopology.overMapPullback (Type u) q).mapIso e).inv ≫
        (s.onTest q i a ha).hom := by
  apply (sheafToPresheaf _ _).map_injective
  ext Z x
  dsimp [FppfSetSplitting.onTest, FppfSetSplitting.transport, fppfSetSplittingPullback]
  simp only [GrothendieckTopology.overMapPullbackComp_inv_app_val_app,
    ← FunctorToTypes.map_comp_apply]
  exact congrArg ((s.split i).hom.val.app _)
    (congrFun (e.inv.val.naturality _) x)

/-- Transporting a splitting along a set-sheaf isomorphism preserves its
label transition maps, since the isomorphism cancels between chart readings. -/
theorem FppfSetSplitting.transport_overlap {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (e : D ≅ D') {Y : Scheme.{u}} (q : Y ⟶ T)
    {i j : s.cover.I₀} (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) :
    ((s.transport e).overlapIso q a b ha hb).hom = (s.overlapIso q a b ha hb).hom := by
  have h (k : s.cover.I₀) (c : Y ⟶ s.cover.X k) (hc : c ≫ s.cover.f k = q) :
      (s.transport e).onTest q k c hc =
        ((fppfTopology.overMapPullback (Type u) q).mapIso e).symm ≪≫ s.onTest q k c hc :=
    Iso.ext (s.transport_onTest e q k c hc)
  simp only [FppfSetSplitting.overlapIso, h, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Transport changes the original set sheaf, while its generated transition
maps on the transported chart labels agree by functoriality. -/
def FppfSetSplitting.transportDataIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (e : D ≅ D') :
    s.moduleDescentData ≅ (s.transport e).moduleDescentData :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    apply ObjectProperty.hom_ext
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    change (splitFreeModulePullbackIso a (s.Label i)).hom ≫
        splitSetFreeModuleMap Y ((s.transport e).overlapIso q a b ha hb).hom.val ≫
          (splitFreeModulePullbackIso b (s.Label j)).inv =
      (splitFreeModulePullbackIso a (s.Label i)).hom ≫
        splitSetFreeModuleMap Y (s.overlapIso q a b ha hb).hom.val ≫
          (splitFreeModulePullbackIso b (s.Label j)).inv
    rw [s.transport_overlap e q a b ha hb])

/-- Effective descent transports the generated free module along the
original set-sheaf isomorphism, before any change of covering family. -/
def FppfSetSplitting.descendedTransportIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (e : D ≅ D') :
    s.descendedModule ≅ (s.transport e).descendedModule :=
  (fppfModuleComparison_fullyFaithful s.cover).preimageIso
    (s.descendedModuleComparison ≪≫ s.transportDataIso e ≪≫
      (s.transport e).descendedModuleComparison.symm)

/-- On each original chart, the descended transport isomorphism identifies
the two local descent readings by the identity on the chart module. -/
theorem FppfSetSplitting.descendedTransportIso_local {T : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (e : D ≅ D') (i : s.cover.I₀) :
    (Q.map (s.cover.f i).op.toLoc).toFunctor.map (s.descendedTransportIso e).hom ≫
        (s.transport e).descendedModuleComparison.hom.hom i =
      s.descendedModuleComparison.hom.hom i := by
  unfold FppfSetSplitting.descendedTransportIso
  change ((fppfModuleComparison s.cover).map
      ((fppfModuleComparison_fullyFaithful s.cover).preimage _)).hom i ≫ _ = _
  rw [(fppfModuleComparison_fullyFaithful s.cover).map_preimage]
  change ((s.descendedModuleComparison.hom.hom i ≫ 𝟙 _) ≫
      (s.transport e).descendedModuleComparison.inv.hom i) ≫
        (s.transport e).descendedModuleComparison.hom.hom i = _
  simp only [Category.comp_id, Category.assoc]
  have h := congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m i)
    (s.transport e).descendedModuleComparison.inv_hom_id
  change (s.transport e).descendedModuleComparison.inv.hom i ≫
      (s.transport e).descendedModuleComparison.hom.hom i = 𝟙 _ at h
  rw [h]
  exact Category.comp_id _

/-- On every test through an original chart, the descended transport
isomorphism commutes with the original and transported chart readings. -/
theorem FppfSetSplitting.descendedTransportIso_test {T : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (e : D ≅ D')
    {Y : Scheme.{u}} (q : Y ⟶ T) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.descendedTransportIso e).hom ≫
        ((s.transport e).descendedTestIso q i a ha).hom =
      (s.descendedTestIso q i a ha).hom := by
  have h := s.descendedTransportIso_local e i
  generalize hm : (s.descendedTransportIso e).hom = m at h ⊢
  rw [(s.transport e).descendedTestIso_hom q i a ha, s.descendedTestIso_hom q i a ha]
  change (Q.map q.op.toLoc).toFunctor.map m ≫
      (Q.mapComp' (s.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app (s.transport e).descendedModule ≫
      (Q.map a.op.toLoc).toFunctor.map
        ((s.transport e).descendedModuleComparison.hom.hom i) = _
  exact testComponent_naturality Q (s.cover.f i) q a ha
    (M := s.descendedModule) (N := (s.transport e).descendedModule)
    (L := s.moduleDescentData.obj i) m (s.descendedModuleComparison.hom.hom i)
    ((s.transport e).descendedModuleComparison.hom.hom i) h

/-- Using a transported source splitting in a cross-comparison is the
same as using the original splitting with the composite set-sheaf isomorphism. -/
theorem FppfSetSplitting.transport_crossIso {T : Scheme.{u}}
    {D D' D'' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D'')
    (e : D ≅ D') (e' : D' ≅ D'') {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (j : t.cover.I₀) (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    ((s.transport e).crossIso t e' q i j a b ha hb).hom =
      (s.crossIso t (e ≪≫ e') q i j a b ha hb).hom := by
  have h : (s.transport e).onTest q i a ha =
      ((fppfTopology.overMapPullback (Type u) q).mapIso e).symm ≪≫ s.onTest q i a ha :=
    Iso.ext (s.transport_onTest e q i a ha)
  have hs : ((s.transport e).setCrossIso t e' q i j a b ha hb).hom =
      (s.setCrossIso t (e ≪≫ e') q i j a b ha hb).hom := by
    simp only [FppfSetSplitting.setCrossIso, h, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_inv, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
  apply ObjectProperty.hom_ext
  change (splitFreeModulePullbackIso a (s.Label i)).hom ≫
      splitSetFreeModuleMap Y ((s.transport e).setCrossIso t e' q i j a b ha hb).hom.val ≫
        (splitFreeModulePullbackIso b (t.Label j)).inv =
    (splitFreeModulePullbackIso a (s.Label i)).hom ≫
      splitSetFreeModuleMap Y (s.setCrossIso t (e ≪≫ e') q i j a b ha hb).hom.val ≫
        (splitFreeModulePullbackIso b (t.Label j)).inv
  rw [hs]

/-- Compare descended modules using the transported original splittings. -/
def FppfSetSplitting.descendedIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D') :
    s.descendedModule ≅ t.descendedModule :=
  s.descendedTransportIso e ≪≫ (s.transport e).changeSplitting t

/-- On a common chart test, the descended isomorphism induced by a
set-sheaf isomorphism is read as its linearized cross-comparison. -/
theorem FppfSetSplitting.descendedIso_test {T : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (e : D ≅ D') {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (j : t.cover.I₀) (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.descendedIso t e).hom ≫
        (t.descendedTestIso q j b hb).hom =
      (s.descendedTestIso q i a ha).hom ≫ (s.crossIso t e q i j a b ha hb).hom := by
  change (Q.map q.op.toLoc).toFunctor.map
      ((s.descendedTransportIso e).hom ≫ ((s.transport e).changeSplitting t).hom) ≫ _ = _
  rw [CategoryTheory.Functor.map_comp, Category.assoc,
    (s.transport e).changeSplitting_test t q i j a b ha hb,
    ← Category.assoc, s.descendedTransportIso_test e q i a ha,
    s.transport_crossIso t e (Iso.refl D') q i j a b ha hb]
  simp only [Iso.trans_refl]

/-- The module cross-comparison from a chart to itself induced by the
identity set-sheaf isomorphism is the identity morphism. -/
theorem FppfSetSplitting.crossIso_self {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) {Y : Scheme.{u}} (q : Y ⟶ T)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.crossIso s (Iso.refl D) q i i a a ha ha).hom = 𝟙 _ := by
  have hs : (s.setCrossIso s (Iso.refl D) q i i a a ha ha).hom = 𝟙 _ := by
    simp only [FppfSetSplitting.setCrossIso, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
  apply ObjectProperty.hom_ext
  let A := splitFreeModulePullbackIso a (s.Label i)
  change A.hom ≫ splitSetFreeModuleMap Y
    (s.setCrossIso s (Iso.refl D) q i i a a ha ha).hom.val ≫ A.inv = 𝟙 _
  rw [hs]
  change A.hom ≫ splitSetFreeModuleMap Y (𝟙 (splitSetPresheaf Y (s.Label i))) ≫ A.inv = 𝟙 _
  rw [splitSetFreeModuleMap_id, Category.id_comp]
  exact A.hom_inv_id

/-- The descended comparison induced by the identity set-sheaf
isomorphism, with the same splitting on both sides, is the identity isomorphism. -/
theorem FppfSetSplitting.descendedIso_refl {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) : s.descendedIso s (Iso.refl D) = Iso.refl _ := by
  apply Iso.ext
  apply fppfModule_hom_ext s.cover
  intro i
  let h := Category.id_comp (s.cover.f i)
  apply (cancel_mono (s.descendedTestIso (s.cover.f i) i (𝟙 _) h).hom).1
  rw [s.descendedIso_test s (Iso.refl D) (s.cover.f i) i i (𝟙 _) (𝟙 _) h h,
    s.crossIso_self (s.cover.f i) i (𝟙 _) h]
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Form a common fppf refinement by intersecting the two covers;
local finite presentation and flatness are preserved under the required maps. -/
private def commonFppfCover {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    FppfCover.{u,u} T := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun _ => inferInstance }
  exact c.inter d

/-- Project the intersection cover to its first covering family. -/
private def commonFppfCoverFst {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (commonFppfCover c d).toPreZeroHypercover.Hom c.toPreZeroHypercover :=
  PreZeroHypercover.interFst _ _

/-- Project the intersection cover to its second covering family. -/
private def commonFppfCoverSnd {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (commonFppfCover c d).toPreZeroHypercover.Hom d.toPreZeroHypercover :=
  PreZeroHypercover.interSnd _ _

/-- Descended comparisons respect composition whenever a single fppf
cover refines all three splittings; equality is checked on that cover using
the composition law for module cross-comparisons. -/
private theorem descendedIso_comp_of_cover {T : Scheme.{u}}
    {D D' D'' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (v : FppfSetSplitting D'') (e : D ≅ D') (e' : D' ≅ D'')
    (cover : FppfCover.{u,u} T)
    (r : cover.toPreZeroHypercover.Hom s.cover.toPreZeroHypercover)
    (r' : cover.toPreZeroHypercover.Hom t.cover.toPreZeroHypercover)
    (r'' : cover.toPreZeroHypercover.Hom v.cover.toPreZeroHypercover) :
    s.descendedIso t e ≪≫ t.descendedIso v e' = s.descendedIso v (e ≪≫ e') := by
  apply Iso.ext
  apply fppfModule_hom_ext cover
  intro z
  apply (cancel_mono (v.descendedTestIso (cover.f z) (r''.s₀ z) (r''.h₀ z) (r''.w₀ z)).hom).1
  change (Q.map (cover.f z).op.toLoc).toFunctor.map
      ((s.descendedIso t e).hom ≫ (t.descendedIso v e').hom) ≫ _ = _
  rw [CategoryTheory.Functor.map_comp, Category.assoc,
    t.descendedIso_test v e' (cover.f z) (r'.s₀ z) (r''.s₀ z)
      (r'.h₀ z) (r''.h₀ z) (r'.w₀ z) (r''.w₀ z),
    ← Category.assoc, s.descendedIso_test t e (cover.f z) (r.s₀ z) (r'.s₀ z)
      (r.h₀ z) (r'.h₀ z) (r.w₀ z) (r'.w₀ z),
    Category.assoc, s.crossIso_comp t v e e' (cover.f z) (r.s₀ z) (r'.s₀ z) (r''.s₀ z)
      (r.h₀ z) (r'.h₀ z) (r''.h₀ z) (r.w₀ z) (r'.w₀ z) (r''.w₀ z),
    s.descendedIso_test v (e ≪≫ e') (cover.f z) (r.s₀ z) (r''.s₀ z)
      (r.h₀ z) (r''.h₀ z) (r.w₀ z) (r''.w₀ z)]

/-- Descended comparisons respect composition of original set-sheaf
isomorphisms, by checking their chart readings on an iterated common refinement. -/
theorem FppfSetSplitting.descendedIso_comp {T : Scheme.{u}}
    {D D' D'' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (v : FppfSetSplitting D'') (e : D ≅ D') (e' : D' ≅ D'') :
    s.descendedIso t e ≪≫ t.descendedIso v e' = s.descendedIso v (e ≪≫ e') := by
  let c := commonFppfCover s.cover t.cover
  let d := commonFppfCover c v.cover
  exact descendedIso_comp_of_cover s t v e e' d
    ((commonFppfCoverFst c v.cover).comp (commonFppfCoverFst s.cover t.cover))
    ((commonFppfCoverFst c v.cover).comp (commonFppfCoverSnd s.cover t.cover))
    (commonFppfCoverSnd c v.cover)

/-- An actual original set-sheaf isomorphism induces an isomorphism of its
descended free modules. Both local-splitting arguments are ordinary witnesses. -/
def freeFppfSetModuleIso {T : Scheme.{u}} (D D' : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit) (e : D ≅ D') :
    freeFppfSetModule D hD ≅ freeFppfSetModule D' hD' :=
  (ObjectProperty.ι _).mapIso
    ((D.splitting hD).descendedIso (D'.splitting hD') e)

/-- The identity isomorphism of a locally split set sheaf induces the
identity isomorphism of its descended free module. -/
theorem freeFppfSetModuleIso_refl {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) : freeFppfSetModuleIso D D hD hD (Iso.refl D) = Iso.refl _ := by
  rw [freeFppfSetModuleIso, FppfSetSplitting.descendedIso_refl]
  exact CategoryTheory.Functor.mapIso_refl _ _

/-- Passing from locally split set sheaves to their descended free modules
preserves composition of set-sheaf isomorphisms. -/
theorem freeFppfSetModuleIso_comp {T : Scheme.{u}} (D D' D'' : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit) (hD'' : D''.IsLocallySplit)
    (e : D ≅ D') (e' : D' ≅ D'') :
    freeFppfSetModuleIso D D' hD hD' e ≪≫ freeFppfSetModuleIso D' D'' hD' hD'' e' =
      freeFppfSetModuleIso D D'' hD hD'' (e ≪≫ e') := by
  simp only [freeFppfSetModuleIso, ← CategoryTheory.Functor.mapIso_trans]
  exact congrArg ((ObjectProperty.ι _).mapIso)
    ((D.splitting hD).descendedIso_comp (D'.splitting hD') (D''.splitting hD'') e e')

/-- Postcomposing a descent comparison by an isomorphism of descent data
postcomposes each test reading by the pullback of its chart component. -/
theorem descentTestIso_postcomp {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D E : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) (k : D ≅ E) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (descentTestIso F (e ≪≫ k) q i a ha).hom =
      (descentTestIso F e q i a ha).hom ≫
        (F.map a.op.toLoc).toFunctor.map (k.hom.hom i) := by
  rw [descentTestIso_hom, descentTestIso_hom]
  simp only [Iso.trans_hom, Pseudofunctor.DescentData.comp_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]

/-- Compare descent data of the pulled-back global object with the
pullback of the given descent datum, using the commuting chart squares and
the pulled-back original descent comparison. -/
def descentPullbackComparison {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) :
    (F.toDescentData g).obj ((F.map p.op.toLoc).toFunctor.obj M) ≅
      (Pseudofunctor.DescentData.pullFunctor F (α := id) w).obj D :=
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F (α := id) w).app M).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor F (α := id) w).mapIso e

/-- Each component of the pullback descent comparison is the
pseudofunctor comparison for the commuting chart square followed by the
pullback of the original chart comparison. -/
theorem descentPullbackComparison_component {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) (i : ι) :
    (descentPullbackComparison F w e).hom.hom i =
      (F.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
        (F.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) := rfl

/-- A chart reading after base change equals the original reading along
the composite test, conjugated by the two composition comparisons. This is
the pseudofunctor coherence identity with the chart morphism included. -/
private theorem testComponent_baseChange {C : Type*} [Category C]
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


/-- Read a base-changed descent comparison on a test by reading the
original datum along the composite test and applying the composition
comparisons for the base map and the chart map. -/
theorem descentTestIso_baseChange {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S')
    (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q) :
    (descentTestIso F (descentPullbackComparison F w e) q i a ha).hom =
      (F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
        (descentTestIso F e (q ≫ p) i (a ≫ r i)
          (by rw [Category.assoc, w, ← Category.assoc, ha])).hom ≫
        (F.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
          (D.obj i) := by
  let ht : (a ≫ r i) ≫ f i = q ≫ p := by
    rw [Category.assoc, w, ← Category.assoc, ha]
  calc
    _ = (F.mapComp' (g i).op.toLoc a.op.toLoc q.op.toLoc
          (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app
            ((F.map p.op.toLoc).toFunctor.obj M) ≫
        (F.map a.op.toLoc).toFunctor.map
          ((F.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
            (F.map (r i).op.toLoc).toFunctor.map (e.hom.hom i)) := by
      rw [descentTestIso_hom, descentPullbackComparison_component]
    _ = (F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
        (F.mapComp' (f i).op.toLoc (a ≫ r i).op.toLoc (q ≫ p).op.toLoc
          (congrArg (fun k => k.op.toLoc) ht)).hom.toNatTrans.app M ≫
        (F.map (a ≫ r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫
        (F.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
          (D.obj i) :=
      testComponent_baseChange F (f i) p (g i) (r i) (w i) q a ha M (D.obj i) (e.hom.hom i)
    _ = _ := by
      rw [descentTestIso_hom]
      exact congrArg
        ((F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫ ·)
        (Category.assoc
          ((F.mapComp' (f i).op.toLoc (a ≫ r i).op.toLoc (q ≫ p).op.toLoc
            (congrArg (fun k => k.op.toLoc) ht)).hom.toNatTrans.app M)
          ((F.map (a ≫ r i).op.toLoc).toFunctor.map (e.hom.hom i))
          ((F.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
            (D.obj i))).symm




/-- The pullback of the descended module has the generated pulled datum. -/
def FppfSetSplitting.descendedPullbackComparison {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T) :
    (fppfModuleComparison (s.cover.pullback₁ f)).obj
        ((Q.map f.op.toLoc).toFunctor.obj s.descendedModule) ≅
      (s.pullback f).moduleDescentData :=
  ((fppfComparisonBaseChange s.cover f).app s.descendedModule).symm ≪≫
    (fppfDescentBaseChange s.cover f).mapIso s.descendedModuleComparison ≪≫
      s.moduleDescentPullbackIso f

/-- Mapping a fully faithful lift of a chain of isomorphisms, then
composing with the final comparison, recovers the chain before its last inverse. -/
private theorem preimageIso_chain_hom_comp {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) (ff : F.FullyFaithful) {M N : C} {D₀ D₁ D₂ : E}
    (a : F.obj M ≅ D₀) (b : D₀ ≅ D₁) (c : D₁ ≅ D₂) (d : F.obj N ≅ D₂) :
    F.map (ff.preimageIso (a ≪≫ b ≪≫ c ≪≫ d.symm)).hom ≫ d.hom =
      (a ≪≫ b ≪≫ c).hom := by
  change F.map (ff.preimage _) ≫ d.hom = _
  rw [ff.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, d.inv_hom_id, Category.comp_id]


/-- On each pulled-back chart, the descended pullback isomorphism
followed by the new local reading recovers the comparison obtained by
base-changing the original descent datum. -/
theorem FppfSetSplitting.descendedPullbackIso_local {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T) (i : s.cover.I₀) :
    (Q.map ((s.cover.pullback₁ f).f i).op.toLoc).toFunctor.map (s.descendedPullbackIso f).hom ≫
        (s.pullback f).descendedModuleComparison.hom.hom i =
      (s.descendedPullbackComparison f).hom.hom i := by
  have h := preimageIso_chain_hom_comp (fppfModuleComparison (s.cover.pullback₁ f))
    (fppfModuleComparison_fullyFaithful (s.cover.pullback₁ f))
    (M := (Q.map f.op.toLoc).toFunctor.obj s.descendedModule)
    (N := (s.pullback f).descendedModule)
    (D₀ := (fppfDescentBaseChange s.cover f).obj
      ((fppfModuleComparison s.cover).obj s.descendedModule))
    (D₁ := (fppfDescentBaseChange s.cover f).obj s.moduleDescentData)
    (D₂ := (s.pullback f).moduleDescentData)
    (((fppfComparisonBaseChange s.cover f).app s.descendedModule).symm)
    ((fppfDescentBaseChange s.cover f).mapIso s.descendedModuleComparison)
    (s.moduleDescentPullbackIso f) (s.pullback f).descendedModuleComparison
  exact congrArg (fun m : (fppfModuleComparison (s.cover.pullback₁ f)).obj
      ((Q.map f.op.toLoc).toFunctor.obj s.descendedModule) ⟶ (s.pullback f).moduleDescentData =>
    m.hom i) h


/-- On any test through a pulled-back chart, the descended pullback
isomorphism commutes with the reading determined by the pulled-back
descent comparison. -/
theorem FppfSetSplitting.descendedPullbackIso_test {T T' : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (f : T' ⟶ T)
    {Y : Scheme.{u}} (q : Y ⟶ T') (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.descendedPullbackIso f).hom ≫
        ((s.pullback f).descendedTestIso q i a ha).hom =
      (descentTestIso Q (s.descendedPullbackComparison f) q i a ha).hom := by
  have h := s.descendedPullbackIso_local f i
  generalize hm : (s.descendedPullbackIso f).hom = m at h ⊢
  rw [(s.pullback f).descendedTestIso_hom q i a ha, descentTestIso_hom]
  exact testComponent_naturality Q ((s.cover.pullback₁ f).f i) q a ha
    (M := (Q.map f.op.toLoc).toFunctor.obj s.descendedModule)
    (N := (s.pullback f).descendedModule) (L := (s.pullback f).moduleDescentData.obj i)
    m ((s.descendedPullbackComparison f).hom.hom i)
      ((s.pullback f).descendedModuleComparison.hom.hom i) h

/-- A common original fppf cover, used to compare generated local maps. -/
def fppfCommonCover {T : Scheme.{u}} (c d : FppfCover.{u,u} T) : FppfCover.{u,u} T :=
  commonFppfCover c d

/-- The first ordinary covering-family refinement. -/
def fppfCommonCoverFst {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (fppfCommonCover c d).toPreZeroHypercover.Hom c.toPreZeroHypercover :=
  commonFppfCoverFst c d

/-- The second ordinary covering-family refinement. -/
def fppfCommonCoverSnd {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (fppfCommonCover c d).toPreZeroHypercover.Hom d.toPreZeroHypercover :=
  commonFppfCoverSnd c d

end SHIGURE.StackQuantities
