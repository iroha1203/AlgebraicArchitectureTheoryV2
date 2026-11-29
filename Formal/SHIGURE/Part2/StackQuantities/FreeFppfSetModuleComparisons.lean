import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModule
import Formal.SHIGURE.Part2.Schemes.FppfDescentBaseChange

/-! # Comparisons for free modules on locally split fppf set sheaves -/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent

universe u

/-- Local splitting is invariant under an original set-sheaf isomorphism. -/
theorem FppfSetCarrier.IsLocallySplit.ofIso {T : Scheme.{u}} {D D' : FppfSetCarrier T}
    (hD : D.IsLocallySplit) (e : D ≅ D') : D'.IsLocallySplit := by
  let s := D.splitting hD
  exact FppfSetSplitting.isLocallySplit
    { cover := s.cover
      Label := s.Label
      split := fun i => (fppfTopology.overMapPullback (Type u) (s.cover.f i)).mapIso e.symm ≪≫ s.split i }

/-- Pull back the original splitting cover and its actual set-sheaf
isomorphisms along an arbitrary scheme morphism. -/
def FppfSetSplitting.pullback {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) :
    FppfSetSplitting ((fppfTopology.overMapPullback (Type u) f).obj D) where
  cover := s.cover.pullback₁ f
  Label := s.Label
  split i :=
    (fppfTopology.overMapPullbackComp (Type u) ((s.cover.pullback₁ f).f i) f).app D ≪≫
      (fppfTopology.overMapPullbackCongr (Type u) (s.cover.pullbackHom_map f i).symm).app D ≪≫
        fppfSetSplittingPullback (s.split i) (s.cover.pullbackHom f i)

/-- Arbitrary slice-site pullback preserves local splitting. -/
theorem FppfSetCarrier.IsLocallySplit.pullback {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (hD : D.IsLocallySplit) (f : T' ⟶ T) :
    FppfSetCarrier.IsLocallySplit ((fppfTopology.overMapPullback (Type u) f).obj D) :=
  ((D.splitting hD).pullback f).isLocallySplit

/-- Compose original fppf splitting covers. The composite family and its
splittings are constructed from the given covers and set-sheaf maps. -/
def FppfSetSplitting.bind {T : Scheme.{u}} {D : FppfSetCarrier T}
    (cover : FppfCover.{u,u} T)
    (s : ∀ i, FppfSetSplitting ((fppfTopology.overMapPullback (Type u) (cover.f i)).obj D)) :
    FppfSetSplitting D where
  cover :=
    { I₀ := (i : cover.I₀) × (s i).cover.I₀
      X ij := (s ij.1).cover.X ij.2
      f ij := (s ij.1).cover.f ij.2 ≫ cover.f ij.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        constructor
        · intro x
          obtain ⟨y, hy⟩ := cover.covers x
          obtain ⟨z, hz⟩ := (s (cover.idx x)).cover.covers y
          refine ⟨⟨cover.idx x, (s (cover.idx x)).cover.idx y⟩, z, ?_⟩
          exact (congrArg (cover.f (cover.idx x)) hz).trans hy
        · rintro ⟨i, j⟩
          letI := (cover.map_prop i).1
          letI := (cover.map_prop i).2
          letI := ((s i).cover.map_prop j).1
          letI := ((s i).cover.map_prop j).2
          exact ⟨inferInstance, inferInstance⟩ }
  Label ij := (s ij.1).Label ij.2
  split ij :=
    ((fppfTopology.overMapPullbackComp (Type u) ((s ij.1).cover.f ij.2) (cover.f ij.1)).app D).symm ≪≫
      (s ij.1).split ij.2

/-- Local splitting can be checked on any original fppf covering family. -/
theorem FppfSetCarrier.IsLocallySplit.of_cover {T : Scheme.{u}} {D : FppfSetCarrier T}
    (cover : FppfCover.{u,u} T)
    (h : ∀ i, FppfSetCarrier.IsLocallySplit
      ((fppfTopology.overMapPullback (Type u) (cover.f i)).obj D)) :
    D.IsLocallySplit :=
  (FppfSetSplitting.bind cover (fun i => FppfSetCarrier.splitting
    ((fppfTopology.overMapPullback (Type u) (cover.f i)).obj D) (h i))).isLocallySplit

/-- Join two original splitting covers without discarding either family. -/
def FppfSetSplitting.sum {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) : FppfSetSplitting D where
  cover :=
    { I₀ := s.cover.I₀ ⊕ t.cover.I₀
      X := Sum.elim s.cover.X t.cover.X
      f := fun
        | .inl i => s.cover.f i
        | .inr i => t.cover.f i
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ⟨Sum.inl (s.cover.idx x), s.cover.covers x⟩, ?_⟩
        rintro (i | i)
        · exact s.cover.map_prop i
        · exact t.cover.map_prop i }
  Label := Sum.elim s.Label t.Label
  split := fun
    | .inl i => s.split i
    | .inr i => t.split i

/-- Reindex a descent datum along a map of chart indices, retaining the
objects, transition maps and compatibility proofs at the selected indices. -/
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

/-- Reindex an isomorphism of descent data by selecting its component
isomorphisms at the new chart indices. -/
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

/-- Canonical descent data for the reindexed family identify with the
reindexing of the original canonical datum, through identity chart components. -/
private def restrictCanonicalIso {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι κ : Type*} {X : ι → C} (f : ∀ i, X i ⟶ S) (α : κ → ι)
    (M : F.obj (.mk (op S))) :
    (F.toDescentData (fun j => f (α j))).obj M ≅ restrictIndexObj α ((F.toDescentData f).obj M) :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl)

/-- The left subfamily of the joined splitting has the original left
module descent datum, with identity comparisons on all chart modules. -/
private def FppfSetSplitting.sumLeftDataIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) :
    restrictIndexObj (fun i : s.cover.I₀ => Sum.inl i) (s.sum t).moduleDescentData ≅
      s.moduleDescentData :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl)

/-- The right subfamily of the joined splitting has the original right
module descent datum, with identity comparisons on all chart modules. -/
private def FppfSetSplitting.sumRightDataIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) :
    restrictIndexObj (fun i : t.cover.I₀ => Sum.inr i) (s.sum t).moduleDescentData ≅
      t.moduleDescentData :=
  Pseudofunctor.DescentData.isoMk (fun _ => Iso.refl _) (by
    intro Y q i j a b ha hb
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl)

/-- Read the module descended from the joined cover on the left cover.
Restricting its descent comparison identifies the resulting datum with the
module datum generated by the left splitting. -/
private def FppfSetSplitting.sumLeftComparison {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) :
    (fppfModuleComparison s.cover).obj (s.sum t).descendedModule ≅ s.moduleDescentData :=
  restrictCanonicalIso quasiCoherentModulesPseudofunctor (s.sum t).cover.f
    (fun i : s.cover.I₀ => Sum.inl i) (s.sum t).descendedModule ≪≫
      restrictIndexIso (F := quasiCoherentModulesPseudofunctor) (f := (s.sum t).cover.f)
        (fun i : s.cover.I₀ => Sum.inl i) (s.sum t).descendedModuleComparison ≪≫ s.sumLeftDataIso t

/-- Read the module descended from the joined cover on the right cover.
Restricting its descent comparison identifies the resulting datum with the
module datum generated by the right splitting. -/
private def FppfSetSplitting.sumRightComparison {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) :
    (fppfModuleComparison t.cover).obj (s.sum t).descendedModule ≅ t.moduleDescentData :=
  restrictCanonicalIso quasiCoherentModulesPseudofunctor (s.sum t).cover.f
    (fun i : t.cover.I₀ => Sum.inr i) (s.sum t).descendedModule ≪≫
      restrictIndexIso (F := quasiCoherentModulesPseudofunctor) (f := (s.sum t).cover.f)
        (fun i : t.cover.I₀ => Sum.inr i) (s.sum t).descendedModuleComparison ≪≫ s.sumRightDataIso t

/-- Descent from the joined covering family recovers the first splitting. -/
def FppfSetSplitting.sumLeftIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) : (s.sum t).descendedModule ≅ s.descendedModule :=
  (fppfModuleComparison_fullyFaithful s.cover).preimageIso
    (s.sumLeftComparison t ≪≫ s.descendedModuleComparison.symm)

/-- Descent from the joined covering family recovers the second splitting. -/
def FppfSetSplitting.sumRightIso {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) : (s.sum t).descendedModule ≅ t.descendedModule :=
  (fppfModuleComparison_fullyFaithful t.cover).preimageIso
    (s.sumRightComparison t ≪≫ t.descendedModuleComparison.symm)

/-- Changing the original splitting cover gives an actual module isomorphism. -/
def FppfSetSplitting.changeSplitting {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s t : FppfSetSplitting D) : s.descendedModule ≅ t.descendedModule :=
  (s.sumLeftIso t).symm ≪≫ s.sumRightIso t

/-- The single-chart fppf cover consisting of the identity scheme map. -/
private def identityFppfCover (T : Scheme.{u}) : FppfCover.{u,u} T where
  I₀ := PUnit.{u+1}
  X _ := T
  f _ := 𝟙 T
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => ⟨PUnit.unit, x, rfl⟩, fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- A chosen global splitting is an original splitting over the identity cover. -/
def FppfSetSplitting.ofGlobalSplit {T : Scheme.{u}} (D : FppfSetCarrier T) {X : Type u}
    (e : D.val ≅ splitSetPresheaf T X) : FppfSetSplitting D where
  cover := identityFppfCover T
  Label _ := X
  split _ := (fppfTopology.overMapPullbackId (Type u) T).app D ≪≫
    (fullyFaithfulSheafToPresheaf _ _).preimageIso e

/-- The descended free module of an actually split fppf sheaf is the
free module on its chosen labels. The comparison uses the original
splitting and the common-cover descent isomorphism. -/
def freeFppfSetModuleSplitIso {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) {X : Type u} (e : D.val ≅ splitSetPresheaf T X) :
    freeFppfSetModule D hD ≅ splitFreeModule T X := by
  let s := D.splitting hD
  let t := FppfSetSplitting.ofGlobalSplit D e
  exact (ObjectProperty.ι _).mapIso (s.changeSplitting t) ≪≫
    ((Scheme.Modules.pullbackId T).app t.descendedModule.obj).symm ≪≫
      t.descendedLocalIso PUnit.unit

/-- Actual affine sections of the descended free module, read through an
original global set-sheaf splitting, are finitely supported label coefficients. -/
def freeFppfSetModuleSplitAffineSections {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) {X : Type u} (e : D.val ≅ splitSetPresheaf T X)
    (U : T.affineOpens) :
    (freeFppfSetModule D hD).val.obj (op U.1) ≅ ModuleCat.of Γ(T, U.1) (X →₀ Γ(T, U.1)) :=
  (SheafOfModules.evaluation T.ringCatSheaf (op U.1)).mapIso (freeFppfSetModuleSplitIso D hD e) ≪≫
    splitFreeModuleAffineSections T X U

/-- The forward constant-sheaf pullback comparison has identity underlying
presheaf map, so it preserves each locally constant label section. -/
private theorem splitPullback_hom_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).hom.val = 𝟙 (splitSetPresheaf T' X) := rfl

/-- The inverse constant-sheaf pullback comparison has identity underlying
presheaf map, so it preserves each locally constant label section. -/
private theorem splitPullback_inv_val {T T' : Scheme.{u}} (f : T' ⟶ T) (X : Type u) :
    (splitFppfSetPullbackIso f X).inv.val = 𝟙 (splitSetPresheaf T' X) := rfl

/-- Pulling back the original splitting cover gives the same overlap set
map on every test object as its original square over the base. -/
theorem FppfSetSplitting.pullback_overlap {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) {Y : Scheme.{u}} (q : Y ⟶ T')
    {i j : s.cover.I₀} (a : Y ⟶ (s.cover.pullback₁ f).X i)
    (b : Y ⟶ (s.cover.pullback₁ f).X j)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) (hb : b ≫ (s.cover.pullback₁ f).f j = q) :
    ((s.pullback f).overlapIso q a b ha hb).hom.val =
      (s.overlapIso (q ≫ f) (a ≫ s.cover.pullbackHom f i) (b ≫ s.cover.pullbackHom f j)
        (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])
        (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, hb])).hom.val := by
  ext Z x
  dsimp [FppfSetSplitting.overlapIso, FppfSetSplitting.onTest,
    fppfSetSplittingPullback, FppfSetSplitting.pullback]
  simp only [GrothendieckTopology.overMapPullbackComp_inv_app_val_app,
    GrothendieckTopology.overMapPullbackComp_hom_app_val_app,
    splitPullback_hom_val, splitPullback_inv_val,
    CategoryTheory.Functor.sheafPushforwardContinuous_obj_val_map,
    ← FunctorToTypes.map_comp_apply, ← op_comp]
  rfl

/-- The iterated free-module pullback comparison factors as the comparison
for the composite followed by the inverse comparison along the second map. -/
private theorem splitPullbackCompFactor {T U V : Scheme.{u}}
    (f : U ⟶ T) (g : V ⟶ U) (X : Type u) :
    (Scheme.Modules.pullbackComp g f).inv.app (splitFreeModule T X) ≫
        (Scheme.Modules.pullback g).map (splitFreeModulePullbackIso f X).hom =
      (splitFreeModulePullbackIso (g ≫ f) X).hom ≫ (splitFreeModulePullbackIso g X).inv := by
  have e := congrArg (fun h => h ≫ (splitFreeModulePullbackIso g X).inv)
    (splitFreeModulePullbackIso_comp_inv f g X)
  simpa only [Category.assoc, (splitFreeModulePullbackIso g X).hom_inv_id,
    Category.comp_id] using e.symm

/-- Base change of the generated module descent datum is the datum
generated by the pulled-back original splitting cover. -/
def FppfSetSplitting.moduleDescentPullbackIso {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) :
    (fppfDescentBaseChange s.cover f).obj s.moduleDescentData ≅ (s.pullback f).moduleDescentData := by
  refine Pseudofunctor.DescentData.isoMk
    (F := quasiCoherentModulesPseudofunctor) (f := (s.cover.pullback₁ f).f)
    (fun i => ObjectProperty.isoMk _ (splitFreeModulePullbackIso (s.cover.pullbackHom f i) (s.Label i))) ?_
  intro Y q i j a b ha hb
  apply ObjectProperty.hom_ext
  let hi := s.cover.pullbackHom f i
  let hj := s.cover.pullbackHom f j
  let A := splitFreeModulePullbackIso a (s.Label i)
  let B := splitFreeModulePullbackIso b (s.Label j)
  let H₁ := splitFreeModulePullbackIso hi (s.Label i)
  let H₂ := splitFreeModulePullbackIso hj (s.Label j)
  let A' := splitFreeModulePullbackIso (a ≫ hi) (s.Label i)
  let B' := splitFreeModulePullbackIso (b ≫ hj) (s.Label j)
  let C₁ := (Scheme.Modules.pullbackComp a hi).app (splitFreeModule (s.cover.X i) (s.Label i))
  let C₂ := (Scheme.Modules.pullbackComp b hj).app (splitFreeModule (s.cover.X j) (s.Label j))
  let α' := ((s.pullback f).overlapIso q a b ha hb).hom.val
  let α := (s.overlapIso (q ≫ f) (a ≫ hi) (b ≫ hj)
    (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, ha])
    (by rw [Category.assoc, s.cover.pullbackHom_map, ← Category.assoc, hb])).hom.val
  have es : α' = α := s.pullback_overlap f q a b ha hb
  have el : (Scheme.Modules.pullback a).map H₁.hom ≫ A.hom = C₁.hom ≫ A'.hom := by
    have e := congrArg (fun h => C₁.hom ≫ h)
      (splitFreeModulePullbackIso_comp_inv hi a (s.Label i))
    change C₁.hom ≫ A'.hom =
      C₁.hom ≫ C₁.inv ≫ (Scheme.Modules.pullback a).map H₁.hom ≫ A.hom at e
    simpa only [Category.assoc, C₁.hom_inv_id_assoc] using e.symm
  have er : C₂.inv ≫ (Scheme.Modules.pullback b).map H₂.hom = B'.hom ≫ B.inv :=
    splitPullbackCompFactor hj b (s.Label j)
  have hn : (((fppfDescentBaseChange s.cover f).obj s.moduleDescentData).hom q a b ha hb).hom =
      C₁.hom ≫ (A'.hom ≫ splitSetFreeModuleMap Y α ≫ B'.inv) ≫ C₂.inv := by
    dsimp only [fppfDescentBaseChange, Pseudofunctor.DescentData.pullFunctor,
      Pseudofunctor.DescentData.pullFunctorObj]
    change (Pseudofunctor.DescentData.pullFunctorObjHom
      (F := quasiCoherentModulesPseudofunctor) (f := s.cover.f) (p := f)
      (f' := (s.cover.pullback₁ f).f) (α := id)
      (p' := fun i => s.cover.pullbackHom f i) (s.cover.pullbackHom_map f)
      s.moduleDescentData (a ≫ (s.cover.pullback₁ f).f i) a b rfl (hb.trans ha.symm)).hom = _
    rw [Pseudofunctor.DescentData.pullFunctorObjHom_eq
      (F := quasiCoherentModulesPseudofunctor) (f := s.cover.f) (p := f)
      (f' := (s.cover.pullback₁ f).f) (α := id)
      (p' := fun i => s.cover.pullbackHom f i) (s.cover.pullbackHom_map f)
      s.moduleDescentData (a ≫ (s.cover.pullback₁ f).f i) a b
      (q ≫ f) (a ≫ hi) (b ≫ hj) rfl (hb.trans ha.symm) (congrArg (· ≫ f) ha) rfl rfl]
    rfl
  change (Scheme.Modules.pullback a).map H₁.hom ≫
      (A.hom ≫ splitSetFreeModuleMap Y α' ≫ B.inv) =
    (((fppfDescentBaseChange s.cover f).obj s.moduleDescentData).hom q a b ha hb).hom ≫
      (Scheme.Modules.pullback b).map H₂.hom
  rw [hn]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback a).map H₁.hom), el]
  simp only [Category.assoc]
  rw [er, es]
  simp only [B'.inv_hom_id_assoc]

/-- Effective descent commutes with arbitrary scheme pullback for the
free module generated by the original splitting. -/
def FppfSetSplitting.descendedPullbackIso {T T' : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (f : T' ⟶ T) :
    (quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.obj s.descendedModule ≅
      (s.pullback f).descendedModule :=
  (fppfModuleComparison_fullyFaithful (s.cover.pullback₁ f)).preimageIso
    (((fppfComparisonBaseChange s.cover f).app s.descendedModule).symm ≪≫
      (fppfDescentBaseChange s.cover f).mapIso s.descendedModuleComparison ≪≫
        s.moduleDescentPullbackIso f ≪≫ (s.pullback f).descendedModuleComparison.symm)

/-- The descended free module on a locally split fppf sheaf commutes
with arbitrary scheme pullback, including morphisms which are not flat. -/
def freeFppfSetModulePullbackIso {T T' : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (f : T' ⟶ T) :
    (Scheme.Modules.pullback f).obj (freeFppfSetModule D hD) ≅
      freeFppfSetModule ((fppfTopology.overMapPullback (Type u) f).obj D) (hD.pullback f) := by
  let s := D.splitting hD
  let t := FppfSetCarrier.splitting ((fppfTopology.overMapPullback (Type u) f).obj D) (hD.pullback f)
  exact (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f ≪≫ (s.pullback f).changeSplitting t)

end SHIGURE.StackQuantities
