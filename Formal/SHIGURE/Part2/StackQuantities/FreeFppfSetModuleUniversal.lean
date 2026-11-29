import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleFunctoriality

/-! # Values on the original locally split set carrier

Definition 6.9 starts with a value for each original local set label.  The
values below are such sections, with compatibility on the actual fppf
splitting overlap.  They are not maps from the descended quantity module.

Implementation notes: the values use the splitting already chosen in the
construction of the free module.  Compatibility uses the linearization of
the original set-sheaf transition; hence locally varying labels, as well as
infinite label sets, retain their original meaning.  Effective descent is
used only to prove the universal property.  The global value sheaf is
quasi-coherent, which includes the structure sheaf used in Theorem 6.10;
the arbitrary affine value-module assertion of Definition 6.9 does not
require an additional hypothesis on its coefficient module.

Mathlib provides `PresheafOfModules.freeObj` and
`SheafOfModules.free/freeHomEquiv`.  The former is free on every fppf
section before sheafification; it does not by itself identify a
quasi-coherent Zariski module.  The latter is the free Zariski module on
a globally given label set.  Effective quasi-coherent descent therefore
constructs the module on the original fppf splitting charts.  The
correspondence proved here uses mathlib's `freeHomEquiv` on those charts
and full faithfulness of effective descent to recover the same original
label values and their actual set-sheaf overlap maps.  Directly taking
the sectionwise free presheaf as the descended Zariski module would
omit precisely this comparison.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- The quasi-coherent target, as an object of the actual descent category. -/
private def valueModule {T : Scheme.{u}} (N : T.Modules)
    (hN : IsQuasiCoherentModule N) : quasiCoherentModulesPseudofunctor.obj (.mk (op T)) :=
  ⟨N, hN⟩

/-- A label assignment defines its free linear extension on one splitting chart. -/
def FppfSetSplitting.extendValues {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (i : s.cover.I₀)
    (v : s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections) :
    splitFreeModule (s.cover.X i) (s.Label i) ⟶
      (Scheme.Modules.pullback (s.cover.f i)).obj N :=
  (SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N)
    (I := s.Label i)).symm v

/-- The extension reads exactly the independently assigned section at each label. -/
theorem FppfSetSplitting.extendValues_generator {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (i : s.cover.I₀)
    (v : s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (x : s.Label i) :
    SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N)
      (s.extendValues N i v) x = v x :=
  congrFun ((SheafOfModules.freeHomEquiv
    ((Scheme.Modules.pullback (s.cover.f i)).obj N)).apply_symm_apply v) x

/-- The label extension, retaining the actual quasi-coherent descent fibers. -/
private def FppfSetSplitting.extendValuesQC {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (i : s.cover.I₀)
    (v : s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections) :
    s.moduleDescentData.obj i ⟶
      ((fppfModuleComparison s.cover).obj (valueModule N hN)).obj i :=
  ObjectProperty.homMk (s.extendValues N i v)

/-- Reading and extending an actual chart map recovers that map. -/
private theorem FppfSetSplitting.extendValuesQC_read {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (i : s.cover.I₀)
    (f : s.moduleDescentData.obj i ⟶
      ((fppfModuleComparison s.cover).obj (valueModule N hN)).obj i) :
    s.extendValuesQC N hN i
      (SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N) f.hom) = f := by
  apply ObjectProperty.hom_ext
  exact (SheafOfModules.freeHomEquiv
    ((Scheme.Modules.pullback (s.cover.f i)).obj N)).symm_apply_apply f.hom

section ChartMaps

variable {C : Type*} [Category C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
  {ι : Type*} {X : C} {U : ι → C} {f : ∀ i, U i ⟶ X} {A B : F.DescentData f}

/-- The overlap equation for a family of morphisms of descent charts. -/
private def chartMapsCompatible (m : ∀ i, A.obj i ⟶ B.obj i) : Prop :=
  ∀ ⦃Y : C⦄ (q : Y ⟶ X) ⦃i j : ι⦄ (a : Y ⟶ U i) (b : Y ⟶ U j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q),
    (F.map a.op.toLoc).toFunctor.map (m i) ≫ B.hom q a b ha hb =
      A.hom q a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map (m j)

/-- A chartwise presentation of an existing descent morphism inherits its overlap compatibility. -/
private theorem chartMapsCompatible_of_hom (g : A ⟶ B) (m : ∀ i, A.obj i ⟶ B.obj i)
    (h : ∀ i, m i = g.hom i) : chartMapsCompatible m := by
  rw [funext h]
  exact g.comm

/-- Assembles the chosen chart maps into a descent morphism using their overlap equations. -/
private def descentHomOfChartMaps (m : ∀ i, A.obj i ⟶ B.obj i)
    (h : chartMapsCompatible m) : A ⟶ B where
  hom := m
  comm := h

end ChartMaps

/-- Independently assigned original-label values agree under each actual
set-sheaf overlap.  The free extension merely expresses linear compatibility;
the data in this predicate are sections indexed by the original labels. -/
def FppfSetSplitting.ValuesCompatible {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections) : Prop :=
  chartMapsCompatible (A := s.moduleDescentData)
    (B := (fppfModuleComparison s.cover).obj (valueModule N hN))
    (fun i => s.extendValuesQC N hN i (v i))

/-- Values on the actual labels of the original fppf carrier, satisfying
its set-sheaf overlap compatibility.  No descended-module Hom is input data. -/
abbrev FppfSetValues {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N : T.Modules) (hN : IsQuasiCoherentModule N) :=
  {v : ∀ i, (D.splitting hD).Label i →
      ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).obj N).sections //
    (D.splitting hD).ValuesCompatible N hN v}

/-- Read the independent sections assigned by a chartwise arrow. -/
private def FppfSetSplitting.readValues {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (f : s.moduleDescentData ⟶ (fppfModuleComparison s.cover).obj (valueModule N hN))
    (i : s.cover.I₀) :
    s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections :=
  SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N) (f.hom i).hom

/-- Chartwise arrows assign compatible original-label values. -/
private theorem FppfSetSplitting.readValues_compatible {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (f : s.moduleDescentData ⟶ (fppfModuleComparison s.cover).obj (valueModule N hN)) :
    s.ValuesCompatible N hN (s.readValues N hN f) :=
  chartMapsCompatible_of_hom f _ (fun i => s.extendValuesQC_read N hN i (f.hom i))

/-- Independently specified label values extend to an actual descent arrow. -/
private def FppfSetSplitting.valuesDescentHom {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (v : {v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections //
      s.ValuesCompatible N hN v}) :
    s.moduleDescentData ⟶ (fppfModuleComparison s.cover).obj (valueModule N hN) :=
  descentHomOfChartMaps (fun i => s.extendValuesQC N hN i (v.val i)) v.property

/-- Label values are equivalent to arrows between the original free
splitting descent datum and the target's canonical descent datum. -/
private def FppfSetSplitting.valuesDescentHomEquiv {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D)
    (N : T.Modules) (hN : IsQuasiCoherentModule N) :
    (s.moduleDescentData ⟶ (fppfModuleComparison s.cover).obj (valueModule N hN)) ≃
      {v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections //
        s.ValuesCompatible N hN v} where
  toFun f := ⟨s.readValues N hN f, s.readValues_compatible N hN f⟩
  invFun v := s.valuesDescentHom N hN v
  left_inv f := by
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    exact s.extendValuesQC_read N hN i (f.hom i)
  right_inv v := by
    apply Subtype.ext
    funext i
    exact (SheafOfModules.freeHomEquiv
      ((Scheme.Modules.pullback (s.cover.f i)).obj N)).apply_symm_apply _

/-- Definition 6.9 and Theorem 6.10: the actually descended free set module
represents original label assignments with their actual overlap compatibility.
The source locally splitting condition comes from Definition 6.9; effective
fppf descent discharges the module-gluing step for quasi-coherent targets. -/
private def FppfSetSplitting.descendedHomEquiv {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules) (hN : IsQuasiCoherentModule N) :
    (s.descendedModule.obj ⟶ N) ≃
      {v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections //
        s.ValuesCompatible N hN v} := by
  let homLift : (s.descendedModule.obj ⟶ N) ≃
      (s.descendedModule ⟶ valueModule N hN) :=
    { toFun f := ObjectProperty.homMk f
      invFun f := f.hom
      left_inv _ := rfl
      right_inv _ := rfl }
  exact homLift.trans ((fppfModuleComparison_fullyFaithful s.cover).homEquiv.trans
    ((Iso.homCongr s.descendedModuleComparison (Iso.refl _)).trans
      (s.valuesDescentHomEquiv N hN)))

/-- The generic correspondence reads the actual local counit and generator. -/
private theorem FppfSetSplitting.descendedHomEquiv_apply {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D)
    (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (f : s.descendedModule.obj ⟶ N) (i : s.cover.I₀) (x : s.Label i) :
    (s.descendedHomEquiv N hN f).val i x =
      SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N)
        ((s.descendedLocalIso i).inv ≫ (Scheme.Modules.pullback (s.cover.f i)).map f) x := rfl

/-- The original locally split set carrier represents independent label values
in every quasi-coherent target, by effective descent. -/
def freeFppfSetModuleHomEquiv {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N : T.Modules) (hN : IsQuasiCoherentModule N) :
    (freeFppfSetModule D hD ⟶ N) ≃ FppfSetValues D hD N hN :=
  (D.splitting hD).descendedHomEquiv N hN

/-- The representing correspondence reads every original splitting label
by pulling back the actual module map and applying its local free generator. -/
theorem freeFppfSetModuleHomEquiv_apply {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (f : freeFppfSetModule D hD ⟶ N) (i : (D.splitting hD).cover.I₀)
    (x : (D.splitting hD).Label i) :
    (freeFppfSetModuleHomEquiv D hD N hN f).val i x =
      SheafOfModules.freeHomEquiv
        ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).obj N)
        (((D.splitting hD).descendedLocalIso i).inv ≫
          (Scheme.Modules.pullback ((D.splitting hD).cover.f i)).map f) x :=
  (D.splitting hD).descendedHomEquiv_apply N hN f i x

/-- Postcomposition acts on independently assigned local sections. -/
private def FppfSetSplitting.postcomposeValues {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N N' : T.Modules)
    (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (f : N ⟶ N')
    (v : {v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections //
      s.ValuesCompatible N hN v}) :
    {v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N').sections //
      s.ValuesCompatible N' hN' v} := by
  let g := s.valuesDescentHom N hN v ≫
    (fppfModuleComparison s.cover).map
      (ObjectProperty.homMk f : valueModule N hN ⟶ valueModule N' hN')
  refine ⟨fun i x => SheafOfModules.sectionsMap
    ((Scheme.Modules.pullback (s.cover.f i)).map f) (v.val i x), ?_⟩
  have h := s.readValues_compatible N' hN' g
  have e : s.readValues N' hN' g =
      fun i x => SheafOfModules.sectionsMap
        ((Scheme.Modules.pullback (s.cover.f i)).map f) (v.val i x) := by
    funext i x
    change SheafOfModules.freeHomEquiv ((Scheme.Modules.pullback (s.cover.f i)).obj N')
      (s.extendValues N i (v.val i) ≫ (Scheme.Modules.pullback (s.cover.f i)).map f) x = _
    rw [SheafOfModules.freeHomEquiv_comp_apply
      (s.extendValues N i (v.val i)) ((Scheme.Modules.pullback (s.cover.f i)).map f) x,
      s.extendValues_generator N i (v.val i) x]
  rw [← e]
  exact h

/-- The actual descended Hom correspondence respects local-section postcomposition. -/
private theorem FppfSetSplitting.descendedHomEquiv_postcompose {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (N N' : T.Modules)
    (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (f : N ⟶ N') (g : s.descendedModule.obj ⟶ N) :
    s.descendedHomEquiv N' hN' (g ≫ f) =
      s.postcomposeValues N N' hN hN' f (s.descendedHomEquiv N hN g) := by
  apply Subtype.ext
  funext i x
  change (s.descendedHomEquiv N' hN' (g ≫ f)).val i x =
    SheafOfModules.sectionsMap ((Scheme.Modules.pullback (s.cover.f i)).map f)
      ((s.descendedHomEquiv N hN g).val i x)
  rw [s.descendedHomEquiv_apply, s.descendedHomEquiv_apply]
  rw [Functor.map_comp, ← Category.assoc]
  exact SheafOfModules.freeHomEquiv_comp_apply
    ((s.descendedLocalIso i).inv ≫ (Scheme.Modules.pullback (s.cover.f i)).map g)
    ((Scheme.Modules.pullback (s.cover.f i)).map f) x

/-- Definition 6.9: postcompose each original local-label value directly with
the pulled-back target map.  Compatibility follows from original overlap compatibility. -/
def FppfSetValues.postcompose {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N N' : T.Modules)
    (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (f : N ⟶ N') (v : FppfSetValues D hD N hN) : FppfSetValues D hD N' hN' :=
  (D.splitting hD).postcomposeValues N N' hN hN' f v

/-- Postcomposition reads the directly postcomposed section on each original label. -/
theorem FppfSetValues.postcompose_apply {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N N' : T.Modules)
    (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (f : N ⟶ N') (v : FppfSetValues D hD N hN)
    (i : (D.splitting hD).cover.I₀) (x : (D.splitting hD).Label i) :
    (FppfSetValues.postcompose D hD N N' hN hN' f v).val i x =
      SheafOfModules.sectionsMap
        ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).map f) (v.val i x) := rfl

/-- Definition 6.9: the actual free-set universal property is natural in its value module. -/
theorem freeFppfSetModuleHomEquiv_postcompose {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N N' : T.Modules)
    (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N')
    (f : N ⟶ N') (g : freeFppfSetModule D hD ⟶ N) :
    freeFppfSetModuleHomEquiv D hD N' hN' (g ≫ f) =
      FppfSetValues.postcompose D hD N N' hN hN' f
        (freeFppfSetModuleHomEquiv D hD N hN g) :=
  (D.splitting hD).descendedHomEquiv_postcompose N N' hN hN' f g

end SHIGURE.StackQuantities
