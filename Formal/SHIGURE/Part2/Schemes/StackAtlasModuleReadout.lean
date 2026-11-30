import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackComparison

/-! # Atlas readings of actual source pullback comparisons -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u
/-- The pseudofunctor of quasi-coherent modules and native scheme pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Postcomposing a descent comparison postcomposes each test reading by the pulled-back component map. -/
theorem atlasDescentTestIso_postcomp {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D E : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) (k : D ≅ E) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (atlasDescentTestIso F (e ≪≫ k) q i a ha).hom =
      (atlasDescentTestIso F e q i a ha).hom ≫
        (F.map a.op.toLoc).toFunctor.map (k.hom.hom i) := by
  rw [atlasDescentTestIso_hom, atlasDescentTestIso_hom]
  simp only [Iso.trans_hom, Pseudofunctor.DescentData.comp_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]

/-- Compare the canonical datum of the pulled-back object with the pulled-back original datum. -/
def atlasDescentPullbackComparison {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) :
    (F.toDescentData g).obj ((F.map p.op.toLoc).toFunctor.obj M) ≅
      (Pseudofunctor.DescentData.pullFunctor F (α := id) w).obj D :=
  ((Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso F (α := id) w).app M).symm ≪≫
    (Pseudofunctor.DescentData.pullFunctor F (α := id) w).mapIso e

/-- Each pullback comparison component is the commuting-square constraint followed by the pulled-back chart comparison. -/
theorem atlasDescentPullbackComparison_component {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) (i : ι) :
    (atlasDescentPullbackComparison F w e).hom.hom i =
      (F.isoMapOfCommSq (CommSq.mk (w i)).op.toLoc).hom.toNatTrans.app M ≫
        (F.map (r i).op.toLoc).toFunctor.map (e.hom.hom i) := rfl

/-- A test leg composed with the upper arrow of a base-change square lies over
the composite of its test map with the lower arrow. -/
theorem atlasTestLeg_comp {C : Type*} [Category C] {S S' X X' Y : C}
    {f : X ⟶ S} {p : S' ⟶ S} {g : X' ⟶ S'} {r : X' ⟶ X}
    (w : r ≫ f = g ≫ p) {q : Y ⟶ S'} {a : Y ⟶ X'} (ha : a ≫ g = q) :
    (a ≫ r) ≫ f = q ≫ p := by rw [Category.assoc, w, ← Category.assoc, ha]

/-- A chart reading after base change agrees with the original composite-test reading and native composition constraints. -/
private theorem atlasTestComponent_baseChange {C : Type*} [Category C]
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
          (atlasTestLeg_comp w ha))).hom.toNatTrans.app M ≫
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


/-- Read the base-changed descent comparison by the original composite-test reading, with inverse source and forward chart constraints. -/
theorem atlasDescentTestIso_baseChange {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S S' : C}
    {ι : Type*} {X X' : ι → C} {f : ∀ i, X i ⟶ S} {g : ∀ i, X' i ⟶ S'}
    {p : S' ⟶ S} {r : ∀ i, X' i ⟶ X i} (w : ∀ i, r i ≫ f i = g i ≫ p)
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S')
    (i : ι) (a : Y ⟶ X' i) (ha : a ≫ g i = q) :
    (atlasDescentTestIso F (atlasDescentPullbackComparison F w e) q i a ha).hom =
      (F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
        (atlasDescentTestIso F e (q ≫ p) i (a ≫ r i)
          (atlasTestLeg_comp (w i) ha)).hom ≫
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
      rw [atlasDescentTestIso_hom, atlasDescentPullbackComparison_component]
    _ = (F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫
        (F.mapComp' (f i).op.toLoc (a ≫ r i).op.toLoc (q ≫ p).op.toLoc
          (congrArg (fun k => k.op.toLoc) ht)).hom.toNatTrans.app M ≫
        (F.map (a ≫ r i).op.toLoc).toFunctor.map (e.hom.hom i) ≫
        (F.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
          (D.obj i) :=
      atlasTestComponent_baseChange F (f i) p (g i) (r i) (w i) q a ha M (D.obj i) (e.hom.hom i)
    _ = _ := by
      rw [atlasDescentTestIso_hom]
      exact congrArg
        ((F.mapComp' p.op.toLoc q.op.toLoc (q ≫ p).op.toLoc rfl).inv.toNatTrans.app M ≫ ·)
        (Category.assoc
          ((F.mapComp' (f i).op.toLoc (a ≫ r i).op.toLoc (q ≫ p).op.toLoc
            (congrArg (fun k => k.op.toLoc) ht)).hom.toNatTrans.app M)
          ((F.map (a ≫ r i).op.toLoc).toFunctor.map (e.hom.hom i))
          ((F.mapComp' (r i).op.toLoc a.op.toLoc (a ≫ r i).op.toLoc rfl).hom.toNatTrans.app
            (D.obj i))).symm




/-- A fully faithful preimage of a comparison chain recovers that chain after applying the functor and the target comparison. -/
private theorem atlasPreimageIso_chain_hom_comp {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) (ff : F.FullyFaithful) {M N : C} {D₀ D₁ D₂ : E}
    (a : F.obj M ≅ D₀) (b : D₀ ≅ D₁) (c : D₁ ≅ D₂) (d : F.obj N ≅ D₂) :
    F.map (ff.preimageIso (a ≪≫ b ≪≫ c ≪≫ d.symm)).hom ≫ d.hom =
      (a ≪≫ b ≪≫ c).hom := by
  change F.map (ff.preimage _) ≫ d.hom = _
  rw [ff.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, d.inv_hom_id, Category.comp_id]

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The pulled-back global module recovers the genuine source datum on the
actual pulled-back fppf cover, with the effective-descent counit retained. -/
def descendedPullbackComparison (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (f : Y ⟶ T.base) :
    (fppfModuleComparison (s.cover.pullback₁ f)).obj
        ((Q.map f.op.toLoc).toFunctor.obj (s.descendedModule A)) ≅
      (s.pullback f).moduleDescentData A :=
  (fppfComparisonBaseChange s.cover f).symm.app (s.descendedModule A) ≪≫
    (fppfDescentBaseChange s.cover f).mapIso (s.descendedModuleComparison A) ≪≫
      s.moduleDescentPullbackIso A f

/-- On every actual chart the global source comparison is its original
local descent comparison. -/
theorem descendedPullbackIso_local (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (f : Y ⟶ T.base) (i : s.cover.I₀) :
    (Q.map ((s.cover.pullback₁ f).f i).op.toLoc).toFunctor.map (s.descendedPullbackIso A f).hom ≫
        ((s.pullback f).descendedModuleComparison A).hom.hom i =
      (s.descendedPullbackComparison A f).hom.hom i := by
  have h := atlasPreimageIso_chain_hom_comp (fppfModuleComparison (s.cover.pullback₁ f))
    (fppfModuleComparison_fullyFaithful (s.cover.pullback₁ f))
    (M := (Q.map f.op.toLoc).toFunctor.obj (s.descendedModule A))
    (N := (s.pullback f).descendedModule A)
    (D₀ := (fppfDescentBaseChange s.cover f).obj
      ((fppfModuleComparison s.cover).obj (s.descendedModule A)))
    (D₁ := (fppfDescentBaseChange s.cover f).obj (s.moduleDescentData A))
    (D₂ := (s.pullback f).moduleDescentData A)
    ((fppfComparisonBaseChange s.cover f).symm.app (s.descendedModule A))
    ((fppfDescentBaseChange s.cover f).mapIso (s.descendedModuleComparison A))
    (s.moduleDescentPullbackIso A f) ((s.pullback f).descendedModuleComparison A)
  exact congrArg (fun m : (fppfModuleComparison (s.cover.pullback₁ f)).obj
      ((Q.map f.op.toLoc).toFunctor.obj (s.descendedModule A)) ⟶ (s.pullback f).moduleDescentData A =>
    m.hom i) h

/-- Change the chart factor in a naturality square before specializing the module maps. -/
private theorem chart_naturality_of_hom_eq {C : Type*} [Category C] {X Y Z : C}
    {m : X ⟶ Y} {chart original : Y ⟶ Z} {target : X ⟶ Z}
    (h : m ≫ original = target) (hc : chart = original) : m ≫ chart = target := hc.symm ▸ h

/-- Read naturality on the named chart before choosing a particular pulled cover. -/
private theorem chartTest_naturality (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {M : Q.obj (.mk (op T.base))} (e : (fppfModuleComparison s.cover).obj M ≅ s.moduleDescentData A)
    (m : M ⟶ s.descendedModule A)
    (hm : ∀ i, (Q.map (s.cover.f i).op.toLoc).toFunctor.map m ≫
      (s.descendedModuleComparison A).hom.hom i = e.hom.hom i)
    {Z : Scheme.{u}} (q : Z ⟶ T.base) (i : s.cover.I₀) (a : Z ⟶ s.cover.X i)
    (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map m ≫ (s.descendedTestIso A q i a ha).hom =
      (atlasDescentTestIso Q e q i a ha).hom :=
  chart_naturality_of_hom_eq
    (atlasDescentTestIso_naturality Q e (s.descendedModuleComparison A) m hm q i a ha) rfl

/-- The actual source pullback comparison can be read on any further
chart test, without replacing its source by an image. -/
theorem descendedPullbackIso_test (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y Z : Scheme.{u}} (f : Y ⟶ T.base) (q : Z ⟶ Y) (i : s.cover.I₀)
    (a : Z ⟶ (s.cover.pullback₁ f).X i) (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.descendedPullbackIso A f).hom ≫
        ((s.pullback f).descendedTestIso A q i a ha).hom =
      (atlasDescentTestIso Q (s.descendedPullbackComparison A f) q i a ha).hom :=
  (s.pullback f).chartTest_naturality A (s.descendedPullbackComparison A f)
    (s.descendedPullbackIso A f).hom (s.descendedPullbackIso_local A f) q i a ha

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
