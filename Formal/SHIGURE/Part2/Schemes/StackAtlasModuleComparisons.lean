import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleDescent

/-! # Cover comparisons for modules constructed from an atlas groupoid action -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
universe u
/-- The pseudofunctor of quasi-coherent modules and native scheme pullbacks. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Identify the pullback of a descended object to a test with the pullback of its chosen chart component. -/
def atlasDescentTestIso {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (F.map q.op.toLoc).toFunctor.obj M ≅ (F.map a.op.toLoc).toFunctor.obj (D.obj i) :=
  (Cat.Hom.toNatIso (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha))).app M ≪≫
      (F.map a.op.toLoc).toFunctor.mapIso ((descentEvaluation F f i).mapIso e)

/-- The test reading is the composition constraint followed by the pulled-back chart comparison. -/
theorem atlasDescentTestIso_hom {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (atlasDescentTestIso F e q i a ha).hom =
      (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M ≫
        (F.map a.op.toLoc).toFunctor.map (e.hom.hom i) := rfl

/-- The chart readings satisfy the actual descent transition maps. -/
theorem atlasDescentTestIso_transition {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M : F.obj (.mk (op S))} {D : F.DescentData f}
    (e : (F.toDescentData f).obj M ≅ D) {Y : C} (q : Y ⟶ S)
    (i j : ι) (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (atlasDescentTestIso F e q i a ha).hom ≫ D.hom q a b ha hb =
      (atlasDescentTestIso F e q j b hb).hom := by
  dsimp only [atlasDescentTestIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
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
theorem atlasFppfModule_hom_ext {T : Scheme.{u}} (cover : FppfCover.{u,u} T)
    {M N : Q.obj (.mk (op T))} {a b : M ⟶ N}
    (h : ∀ i, (Q.map (cover.f i).op.toLoc).toFunctor.map a =
      (Q.map (cover.f i).op.toLoc).toFunctor.map b) : a = b := by
  apply (fppfModuleComparison_fullyFaithful cover).map_injective
  exact Pseudofunctor.DescentData.hom_ext h

/-- Pull a comparison between descended objects to an arbitrary test. -/
theorem atlasDescentTestIso_naturality {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S}
    {M N : F.obj (.mk (op S))} {D : F.DescentData f}
    (eM : (F.toDescentData f).obj M ≅ D)
    (eN : (F.toDescentData f).obj N ≅ D) (m : M ⟶ N)
    (hm : ∀ i, (F.map (f i).op.toLoc).toFunctor.map m ≫ eN.hom.hom i = eM.hom.hom i)
    {Y : C} (q : Y ⟶ S) (i : ι) (a : Y ⟶ X i) (ha : a ≫ f i = q) :
    (F.map q.op.toLoc).toFunctor.map m ≫ (atlasDescentTestIso F eN q i a ha).hom =
      (atlasDescentTestIso F eM q i a ha).hom := by
  dsimp only [atlasDescentTestIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    descentEvaluation, Iso.app, Cat.Hom.toNatIso]
  rw [← Category.assoc, (F.mapComp' (f i).op.toLoc a.op.toLoc
    q.op.toLoc (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.naturality m]
  rw [Category.assoc]
  change (F.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc _).hom.toNatTrans.app M ≫
      (F.map a.op.toLoc).toFunctor.map ((F.map (f i).op.toLoc).toFunctor.map m) ≫
        (F.map a.op.toLoc).toFunctor.map (eN.hom.hom i) = _
  rw [← CategoryTheory.Functor.map_comp, hm i]


namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
  (s t : StackAtlasLocalLifts F x T)

/-- Join the actual local lifts while keeping every original cover piece. -/
def sum : StackAtlasLocalLifts F x T where
  cover := combinedFppfCover s.cover t.cover
  leg := fun
    | .inl i => s.leg i
    | .inr i => t.leg i
  comparison := fun
    | .inl i => s.comparison i
    | .inr i => t.comparison i

end StackAtlasLocalLifts

/-- Restrict a descent datum along a map of chart indices, retaining its overlap maps. -/
private def restrictIndexObj {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {S : C}
    {ι κ : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S} (α : κ → ι)
    (D : F.DescentData f) : F.DescentData (fun j => f (α j)) where
  obj j := D.obj (α j)
  hom _ q i j a b ha hb := D.hom q (i₁ := α i) (i₂ := α j) a b ha hb
  pullHom_hom _ _ g q q' hq i j a b ha hb ga gb hga hgb :=
    D.pullHom_hom g q q' hq (i₁ := α i) (i₂ := α j) a b ha hb ga gb hga hgb
  hom_self _ q i a ha := D.hom_self q (i := α i) a ha
  hom_comp _ q i j k a b c ha hb hc :=
    D.hom_comp q (i₁ := α i) (i₂ := α j) (i₃ := α k) a b c ha hb hc

/-- Restrict an isomorphism of descent data by selecting its indexed components. -/
private def restrictIndexIso {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {S : C}
    {ι κ : Type*} {X : ι → C} {f : ∀ i, X i ⟶ S} (α : κ → ι)
    {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) : restrictIndexObj α D₁ ≅ restrictIndexObj α D₂ where
  hom :=
    { hom j := e.hom.hom (α j)
      comm _Y q i j a b ha hb := e.hom.comm q (i₁ := α i) (i₂ := α j) a b ha hb }
  inv :=
    { hom j := e.inv.hom (α j)
      comm _Y q i j a b ha hb := e.inv.comm q (i₁ := α i) (i₂ := α j) a b ha hb }
  hom_inv_id := by
    apply Pseudofunctor.DescentData.hom_ext (F := F) (f := fun j => f (α j))
    intro j
    exact congrArg (fun h : D₁ ⟶ D₁ => h.hom (α j)) e.hom_inv_id
  inv_hom_id := by
    apply Pseudofunctor.DescentData.hom_ext (F := F) (f := fun j => f (α j))
    intro j
    exact congrArg (fun h : D₂ ⟶ D₂ => h.hom (α j)) e.inv_hom_id

/-- The canonical datum of an object on a subfamily agrees with the restricted canonical datum. -/
private def restrictCanonicalIso {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι κ : Type*} {X : ι → C} (f : ∀ i, X i ⟶ S) (α : κ → ι)
    (M : F.obj (.mk (op S))) :
    (F.toDescentData (fun j => f (α j))).obj M ≅ restrictIndexObj α ((F.toDescentData f).obj M) :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl)

/-- Restrict the joined atlas datum to its left charts to recover the first datum by identity components. -/
private def StackAtlasLocalLifts.sumLeftDataIso {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) :
    restrictIndexObj (fun i : s.cover.I₀ => Sum.inl i) ((s.sum t).moduleDescentData A) ≅
      (s.moduleDescentData A) :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl)

/-- Restrict the joined atlas datum to its right charts to recover the second datum by identity components. -/
private def StackAtlasLocalLifts.sumRightDataIso {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) :
    restrictIndexObj (fun i : t.cover.I₀ => Sum.inr i) ((s.sum t).moduleDescentData A) ≅
      (t.moduleDescentData A) :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl)

/-- Compare the joined descended module on the first cover with the first atlas descent datum. -/
private def StackAtlasLocalLifts.sumLeftComparison {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) :
    (fppfModuleComparison s.cover).obj ((s.sum t).descendedModule A) ≅ (s.moduleDescentData A) :=
  restrictCanonicalIso quasiCoherentModulesPseudofunctor (s.sum t).cover.f
    (fun i : s.cover.I₀ => Sum.inl i) ((s.sum t).descendedModule A) ≪≫
      restrictIndexIso (F := quasiCoherentModulesPseudofunctor) (f := (s.sum t).cover.f)
        (fun i : s.cover.I₀ => Sum.inl i) ((s.sum t).descendedModuleComparison A) ≪≫ s.sumLeftDataIso t A

/-- Compare the joined descended module on the second cover with the second atlas descent datum. -/
private def StackAtlasLocalLifts.sumRightComparison {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) :
    (fppfModuleComparison t.cover).obj ((s.sum t).descendedModule A) ≅ (t.moduleDescentData A) :=
  restrictCanonicalIso quasiCoherentModulesPseudofunctor (s.sum t).cover.f
    (fun i : t.cover.I₀ => Sum.inr i) ((s.sum t).descendedModule A) ≪≫
      restrictIndexIso (F := quasiCoherentModulesPseudofunctor) (f := (s.sum t).cover.f)
        (fun i : t.cover.I₀ => Sum.inr i) ((s.sum t).descendedModuleComparison A) ≪≫ s.sumRightDataIso t A

/-- Descent from the joined covering family recovers the first system of atlas lifts. -/
def StackAtlasLocalLifts.sumLeftIso {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) : ((s.sum t).descendedModule A) ≅ (s.descendedModule A) :=
  (fppfModuleComparison_fullyFaithful s.cover).preimageIso
    (s.sumLeftComparison t A ≪≫ (s.descendedModuleComparison A).symm)

/-- Descent from the joined covering family recovers the second system of atlas lifts. -/
def StackAtlasLocalLifts.sumRightIso {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) : ((s.sum t).descendedModule A) ≅ (t.descendedModule A) :=
  (fppfModuleComparison_fullyFaithful t.cover).preimageIso
    (s.sumRightComparison t A ≪≫ (t.descendedModuleComparison A).symm)

/-- Changing the original atlas lifting cover gives an actual module isomorphism. -/
def StackAtlasLocalLifts.changeLifts {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) : (s.descendedModule A) ≅ (t.descendedModule A) :=
  (s.sumLeftIso t A).symm ≪≫ s.sumRightIso t A


/-- The map from joined descent to first descent preserves the counit reading on each left chart. -/
theorem StackAtlasLocalLifts.sumLeftIso_local {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) (i : s.cover.I₀) :
    (Q.map (s.cover.f i).op.toLoc).toFunctor.map (s.sumLeftIso t A).hom ≫
        (s.descendedModuleComparison A).hom.hom i =
      ((s.sum t).descendedModuleComparison A).hom.hom (.inl i) := by
  unfold StackAtlasLocalLifts.sumLeftIso
  change ((fppfModuleComparison s.cover).map
      ((fppfModuleComparison_fullyFaithful s.cover).preimage _)).hom i ≫ _ = _
  rw [(fppfModuleComparison_fullyFaithful s.cover).map_preimage]
  change ((𝟙 _ ≫ ((s.sum t).descendedModuleComparison A).hom.hom (.inl i) ≫ 𝟙 _) ≫
      (s.descendedModuleComparison A).inv.hom i) ≫ (s.descendedModuleComparison A).hom.hom i = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have h := congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m i)
    (s.descendedModuleComparison A).inv_hom_id
  change (s.descendedModuleComparison A).inv.hom i ≫
      (s.descendedModuleComparison A).hom.hom i = 𝟙 _ at h
  rw [h]
  exact Category.comp_id _

/-- The map from joined descent to second descent preserves the counit reading on each right chart. -/
theorem StackAtlasLocalLifts.sumRightIso_local {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) (i : t.cover.I₀) :
    (Q.map (t.cover.f i).op.toLoc).toFunctor.map (s.sumRightIso t A).hom ≫
        (t.descendedModuleComparison A).hom.hom i =
      ((s.sum t).descendedModuleComparison A).hom.hom (.inr i) := by
  unfold StackAtlasLocalLifts.sumRightIso
  change ((fppfModuleComparison t.cover).map
      ((fppfModuleComparison_fullyFaithful t.cover).preimage _)).hom i ≫ _ = _
  rw [(fppfModuleComparison_fullyFaithful t.cover).map_preimage]
  change ((𝟙 _ ≫ ((s.sum t).descendedModuleComparison A).hom.hom (.inr i) ≫ 𝟙 _) ≫
      (t.descendedModuleComparison A).inv.hom i) ≫ (t.descendedModuleComparison A).hom.hom i = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have h := congrArg (fun m => Pseudofunctor.DescentData.Hom.hom m i)
    (t.descendedModuleComparison A).inv_hom_id
  change (t.descendedModuleComparison A).inv.hom i ≫
      (t.descendedModuleComparison A).hom.hom i = 𝟙 _ at h
  rw [h]
  exact Category.comp_id _


/-- An equality of chart comparisons remains an equality on any test factoring through that chart. -/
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


/-- Read the descended module on a test through a chosen atlas chart using the descent counit. -/
def StackAtlasLocalLifts.descendedTestIso {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.obj (s.descendedModule A) ≅
      (Q.map a.op.toLoc).toFunctor.obj ((s.moduleDescentData A).obj i) :=
  atlasDescentTestIso Q (s.descendedModuleComparison A) q i a ha


/-- Expand a descended test reading into the composition constraint and pulled-back counit component. -/
theorem StackAtlasLocalLifts.descendedTestIso_hom {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.descendedTestIso A q i a ha).hom =
      (Q.mapComp' (s.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app (s.descendedModule A) ≫
        (Q.map a.op.toLoc).toFunctor.map ((s.descendedModuleComparison A).hom.hom i) :=
  atlasDescentTestIso_hom Q (s.descendedModuleComparison A) q i a ha


/-- The comparison from joined descent to first descent preserves readings on every test of a left chart. -/
theorem StackAtlasLocalLifts.sumLeftIso_test {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.sumLeftIso t A).hom ≫
        (s.descendedTestIso A q i a ha).hom =
      ((s.sum t).descendedTestIso A q (.inl i) a ha).hom := by
  have h := s.sumLeftIso_local t A i
  generalize hm : (s.sumLeftIso t A).hom = m at h ⊢
  rw [s.descendedTestIso_hom A q i a ha,
    (s.sum t).descendedTestIso_hom A q (.inl i) a ha]
  exact testComponent_naturality Q (s.cover.f i) q a ha
    (M := ((s.sum t).descendedModule A)) (N := (s.descendedModule A))
    (L := (s.moduleDescentData A).obj i) m
    (((s.sum t).descendedModuleComparison A).hom.hom (.inl i))
    ((s.descendedModuleComparison A).hom.hom i) h


/-- The comparison from joined descent to second descent preserves readings on every test of a right chart. -/
theorem StackAtlasLocalLifts.sumRightIso_test {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : t.cover.I₀) (a : Y ⟶ t.cover.X i) (ha : a ≫ t.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.sumRightIso t A).hom ≫
        (t.descendedTestIso A q i a ha).hom =
      ((s.sum t).descendedTestIso A q (.inr i) a ha).hom := by
  have h := s.sumRightIso_local t A i
  generalize hm : (s.sumRightIso t A).hom = m at h ⊢
  rw [t.descendedTestIso_hom A q i a ha,
    (s.sum t).descendedTestIso_hom A q (.inr i) a ha]
  exact testComponent_naturality Q (t.cover.f i) q a ha
    (M := ((s.sum t).descendedModule A)) (N := (t.descendedModule A))
    (L := (t.moduleDescentData A).obj i) m
    (((s.sum t).descendedModuleComparison A).hom.hom (.inr i))
    ((t.descendedModuleComparison A).hom.hom i) h


namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The original structural comparison between any two atlas lifts over
the same test scheme. -/
def structuralCrossIso (s t : StackAtlasLocalLifts F x T) {Y : Scheme.{u}}
    (q : Y ⟶ T.base) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (F.map (a ≫ s.leg i).op.toLoc).toFunctor.obj x ≅
      (F.map (b ≫ t.leg j).op.toLoc).toFunctor.obj x :=
  stackAtlasPullIso (s.comparison i) a (a ≫ s.leg i) q rfl ha ≪≫
    (stackAtlasPullIso (t.comparison j) b (b ≫ t.leg j) q rfl hb).symm

/-- The atlas action on the actual structural arrow compares the two
original pulled-back modules. -/
def crossIso (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Q.map a.op.toLoc).toFunctor.obj ((Q.map (s.leg i).op.toLoc).toFunctor.obj A.module) ≅
      (Q.map b.op.toLoc).toFunctor.obj ((Q.map (t.leg j).op.toLoc).toFunctor.obj A.module) :=
  ((Cat.Hom.toNatIso (Q.mapComp' (s.leg i).op.toLoc a.op.toLoc
    (a ≫ s.leg i).op.toLoc)).app A.module).symm ≪≫
    A.iso (a ≫ s.leg i) (b ≫ t.leg j) (s.structuralCrossIso t q i j a b ha hb) ≪≫
      (Cat.Hom.toNatIso (Q.mapComp' (t.leg j).op.toLoc b.op.toLoc
        (b ≫ t.leg j).op.toLoc)).app A.module

/-- Three actual atlas-lift comparisons compose by the groupoid action law. -/
theorem crossIso_comp (s t v : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base)
    (i : s.cover.I₀) (j : t.cover.I₀) (k : v.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j) (c : Y ⟶ v.cover.X k)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) (hc : c ≫ v.cover.f k = q) :
    (s.crossIso t A q i j a b ha hb).hom ≫ (t.crossIso v A q j k b c hb hc).hom =
      (s.crossIso v A q i k a c ha hc).hom := by
  have hs : (s.structuralCrossIso t q i j a b ha hb).hom ≫
      (t.structuralCrossIso v q j k b c hb hc).hom =
        (s.structuralCrossIso v q i k a c ha hc).hom := by
    simp only [structuralCrossIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
  dsimp only [crossIso, Iso.trans_hom, Iso.symm_hom, StackAtlasModuleAction.iso]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (A.hom _ _ _), A.hom_comp, hs]

/-- A lift compared to itself acts by the identity on its actual module. -/
theorem crossIso_self (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (s.crossIso s A q i i a a ha ha).hom = 𝟙 _ := by
  have hs : (s.structuralCrossIso s q i i a a ha ha).hom = 𝟙 _ := by
    exact (stackAtlasPullIso (s.comparison i) a (a ≫ s.leg i) q rfl ha).hom_inv_id
  dsimp only [crossIso, Iso.trans_hom, Iso.symm_hom, StackAtlasModuleAction.iso]
  rw [hs, A.hom_id, Category.id_comp]
  exact Iso.inv_hom_id _

/-- The choice comparison recovers the given groupoid action on every
common atlas test, rather than only an abstract isomorphism class. -/
theorem changeLifts_test (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.changeLifts t A).hom ≫
        (t.descendedTestIso A q j b hb).hom =
      (s.descendedTestIso A q i a ha).hom ≫ (s.crossIso t A q i j a b ha hb).hom := by
  apply (cancel_epi ((Q.map q.op.toLoc).toFunctor.map (s.sumLeftIso t A).hom)).1
  simp only [changeLifts, Iso.trans_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((Q.map q.op.toLoc).toFunctor.map (s.sumLeftIso t A).hom),
    ← Functor.map_comp, (s.sumLeftIso t A).hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [s.sumRightIso_test t A q j b hb]
  rw [← Category.assoc, s.sumLeftIso_test t A q i a ha]
  have h := atlasDescentTestIso_transition Q ((s.sum t).descendedModuleComparison A) q
    (.inl i) (.inr j) a b ha hb
  simpa only [descendedTestIso] using h.symm

/-- The identity choice of atlas lifts induces the identity descended map. -/
theorem changeLifts_refl (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) :
    s.changeLifts s A = Iso.refl _ := by
  apply Iso.ext
  apply atlasFppfModule_hom_ext s.cover
  intro i
  let h := Category.id_comp (s.cover.f i)
  apply (cancel_mono (s.descendedTestIso A (s.cover.f i) i (𝟙 _) h).hom).1
  rw [s.changeLifts_test s A (s.cover.f i) i i (𝟙 _) (𝟙 _) h h,
    s.crossIso_self A (s.cover.f i) i (𝟙 _) h]
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  exact Category.comp_id _

end StackAtlasLocalLifts

/-- Form an fppf common refinement by intersecting two covers of the same scheme. -/
private def atlasCommonCover {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    FppfCover.{u,u} T := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun _ => inferInstance }
  exact c.inter d

/-- The common refinement maps to the first cover by its first projection. -/
private def atlasCommonCoverFst {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (atlasCommonCover c d).toPreZeroHypercover.Hom c.toPreZeroHypercover :=
  PreZeroHypercover.interFst _ _

/-- The common refinement maps to the second cover by its second projection. -/
private def atlasCommonCoverSnd {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (atlasCommonCover c d).toPreZeroHypercover.Hom d.toPreZeroHypercover :=
  PreZeroHypercover.interSnd _ _

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- A common refining fppf cover detects that successive changes of atlas lifts equal the direct change. -/
private theorem changeLifts_comp_of_cover
    (s t v : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    (cover : FppfCover.{u,u} T.base)
    (r : cover.toPreZeroHypercover.Hom s.cover.toPreZeroHypercover)
    (r' : cover.toPreZeroHypercover.Hom t.cover.toPreZeroHypercover)
    (r'' : cover.toPreZeroHypercover.Hom v.cover.toPreZeroHypercover) :
    s.changeLifts t A ≪≫ t.changeLifts v A = s.changeLifts v A := by
  apply Iso.ext
  apply atlasFppfModule_hom_ext cover
  intro z
  apply (cancel_mono (v.descendedTestIso A (cover.f z) (r''.s₀ z) (r''.h₀ z) (r''.w₀ z)).hom).1
  change (Q.map (cover.f z).op.toLoc).toFunctor.map
      ((s.changeLifts t A).hom ≫ (t.changeLifts v A).hom) ≫ _ = _
  rw [Functor.map_comp, Category.assoc,
    t.changeLifts_test v A (cover.f z) (r'.s₀ z) (r''.s₀ z)
      (r'.h₀ z) (r''.h₀ z) (r'.w₀ z) (r''.w₀ z),
    ← Category.assoc, s.changeLifts_test t A (cover.f z) (r.s₀ z) (r'.s₀ z)
      (r.h₀ z) (r'.h₀ z) (r.w₀ z) (r'.w₀ z),
    Category.assoc, s.crossIso_comp t v A (cover.f z) (r.s₀ z) (r'.s₀ z) (r''.s₀ z)
      (r.h₀ z) (r'.h₀ z) (r''.h₀ z) (r.w₀ z) (r'.w₀ z) (r''.w₀ z),
    s.changeLifts_test v A (cover.f z) (r.s₀ z) (r''.s₀ z)
      (r.h₀ z) (r''.h₀ z) (r.w₀ z) (r''.w₀ z)]

/-- Choice comparisons satisfy the genuine triple-cover composition law. -/
theorem changeLifts_comp (s t v : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x) :
    s.changeLifts t A ≪≫ t.changeLifts v A = s.changeLifts v A := by
  let c := atlasCommonCover s.cover t.cover
  let d := atlasCommonCover c v.cover
  exact changeLifts_comp_of_cover s t v A d
    ((atlasCommonCoverFst c v.cover).comp (atlasCommonCoverFst s.cover t.cover))
    ((atlasCommonCoverFst c v.cover).comp (atlasCommonCoverSnd s.cover t.cover))
    (atlasCommonCoverSnd c v.cover)

end StackAtlasLocalLifts

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- Read the descended module directly as the pullback of the original
atlas module along the composite atlas lift. -/
def linearTestIso (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.obj (s.descendedModule A) ≅
      (Q.map (a ≫ s.leg i).op.toLoc).toFunctor.obj A.module :=
  s.descendedTestIso A q i a ha ≪≫
    ((Cat.Hom.toNatIso (Q.mapComp' (s.leg i).op.toLoc a.op.toLoc
      (a ≫ s.leg i).op.toLoc)).app A.module).symm

/-- The direct atlas readings recover the original action under a change
of cover choices. -/
theorem changeLifts_linearTest (s t : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀) (j : t.cover.I₀)
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ t.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ t.cover.f j = q) :
    (Q.map q.op.toLoc).toFunctor.map (s.changeLifts t A).hom ≫
        (t.linearTestIso A q j b hb).hom =
      (s.linearTestIso A q i a ha).hom ≫
        A.hom _ _ (s.structuralCrossIso t q i j a b ha hb).hom := by
  dsimp only [linearTestIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, s.changeLifts_test t A q i j a b ha hb]
  dsimp only [crossIso, Iso.trans_hom, Iso.symm_hom, StackAtlasModuleAction.iso]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end StackAtlasLocalLifts

end SHIGURE.SchemeDescent
