import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModuleUniversal

/-! # Actual original set sections and their independent values

Definition 6.9 permits locally split fppf carriers, including locally varying
labels.  A value on an actual carrier section is glued on the open fibers of
its original locally constant label.  The construction precedes application
of any quantity-module map.  The readout theorem then identifies that direct
value with evaluation of the actually descended free module.

Implementation notes: this leaf uses the existing original splitting, actual
set-sheaf maps, module section pullback, and `locallyConstantModuleSection`.
It keeps the arbitrary scheme test and the source section visible, rather
than replacing them by a new value certificate.  Coefficient restriction
uses the actual pullback composition comparison.
-/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- Direct original-set values on every test scheme of an original splitting
chart: read the actual set section, then glue the independently given values
on the open fibers of its locally constant label. -/
def FppfSetSplitting.valuesOnTest {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules)
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (i : s.cover.I₀) {Y : Scheme.{u}} (a : Y ⟶ s.cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback (s.cover.f i)).obj N)).sections :=
  locallyConstantModuleSection _
    ((s.split i).hom.val.app (op (Over.mk a)) d)
    (fun x => modulePullbackSection a _ (v i x))

/-- The generator associated to a locally constant original label on a test
of the splitting chart, before applying the descent comparison or a value map. -/
def FppfSetSplitting.labelGeneratorOnTest {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (i : s.cover.I₀) {Y : Scheme.{u}}
    (a : Y ⟶ s.cover.X i) (l : LocallyConstant Y (s.Label i)) :
    ((Scheme.Modules.pullback a).obj
      (splitFreeModule (s.cover.X i) (s.Label i))).sections :=
  locallyConstantModuleSection _ l (fun x => modulePullbackSection a _
    (SheafOfModules.freeSection (R := (s.cover.X i).ringCatSheaf) x))

/-- The original set section gives its actual descended free-module generator
on every test of the splitting chart, by its original set splitting and gluing. -/
def FppfSetSplitting.originalGeneratorOnTest {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (i : s.cover.I₀) {Y : Scheme.{u}}
    (a : Y ⟶ s.cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    ((Scheme.Modules.pullback a).obj
      ((Scheme.Modules.pullback (s.cover.f i)).obj s.descendedModule.obj)).sections :=
  SheafOfModules.sectionsMap ((Scheme.Modules.pullback a).map (s.descendedLocalIso i).inv)
    (s.labelGeneratorOnTest i a ((s.split i).hom.val.app (op (Over.mk a)) d))

/-- Reading a free sheaf map applies it to the actual original free generator. -/
private theorem freeHomEquiv_sectionsMap {Y : Scheme.{u}} {X : Type u}
    {M : Y.Modules} (f : splitFreeModule Y X ⟶ M) (x : X) :
    SheafOfModules.freeHomEquiv M f x =
      SheafOfModules.sectionsMap f
        (SheafOfModules.freeSection (R := Y.ringCatSheaf) x) := by
  simpa only [Category.id_comp] using
    (SheafOfModules.freeHomEquiv_comp_apply (𝟙 (splitFreeModule Y X)) f x)

/-- Gluing any locally constant original label is evaluation of its free
extension; this API also handles an original section after reading its label. -/
theorem FppfSetSplitting.labelValues_eq_extend {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules)
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (i : s.cover.I₀) {Y : Scheme.{u}} (a : Y ⟶ s.cover.X i)
    (l : LocallyConstant Y (s.Label i)) :
    locallyConstantModuleSection _ l (fun x => modulePullbackSection a _ (v i x)) =
      SheafOfModules.sectionsMap ((Scheme.Modules.pullback a).map
        (s.extendValues N i (v i))) (s.labelGeneratorOnTest i a l) := by
  change locallyConstantModuleSection _ _ _ =
    SheafOfModules.sectionsMap _ (locallyConstantModuleSection _ _ _)
  rw [locallyConstantModuleSection_map]
  congr 1
  funext x
  rw [modulePullbackSection_map a (s.extendValues N i (v i))
    (SheafOfModules.freeSection (R := (s.cover.X i).ringCatSheaf) x)]
  exact congrArg (modulePullbackSection a _)
    ((s.extendValues_generator N i (v i) x).symm.trans
      (freeHomEquiv_sectionsMap (s.extendValues N i (v i)) x))

/-- Direct gluing of original-label values is evaluation of their free
extension after the actual coefficient restriction. -/
theorem FppfSetSplitting.valuesOnTest_eq_extend {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules)
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (i : s.cover.I₀) {Y : Scheme.{u}} (a : Y ⟶ s.cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    s.valuesOnTest N v i a d =
      SheafOfModules.sectionsMap ((Scheme.Modules.pullback a).map
        (s.extendValues N i (v i)))
        (s.labelGeneratorOnTest i a ((s.split i).hom.val.app (op (Over.mk a)) d)) :=
  s.labelValues_eq_extend N v i a ((s.split i).hom.val.app (op (Over.mk a)) d)

/-- Independently assigned original set-section values on every splitting-chart test. -/
def FppfSetValues.valueOnTest {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (v : FppfSetValues D hD N hN) (i : (D.splitting hD).cover.I₀)
    {Y : Scheme.{u}} (a : Y ⟶ (D.splitting hD).cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) ((D.splitting hD).cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    ((Scheme.Modules.pullback a).obj
      ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).obj N)).sections :=
  (D.splitting hD).valuesOnTest N v.val i a d

/-- The actual descended free-module map evaluates every original set section
at its directly glued value, on every scheme test of the original splitting. -/
theorem freeFppfSetModuleHomEquiv_valueOnTest {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (f : freeFppfSetModule D hD ⟶ N) (i : (D.splitting hD).cover.I₀)
    {Y : Scheme.{u}} (a : Y ⟶ (D.splitting hD).cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) ((D.splitting hD).cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    FppfSetValues.valueOnTest D hD N hN (freeFppfSetModuleHomEquiv D hD N hN f) i a d =
      SheafOfModules.sectionsMap
        ((Scheme.Modules.pullback a).map
          ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).map f))
        ((D.splitting hD).originalGeneratorOnTest i a d) := by
  let s := D.splitting hD
  let v := freeFppfSetModuleHomEquiv D hD N hN f
  have h : s.extendValues N i (v.val i) =
      (s.descendedLocalIso i).inv ≫ (Scheme.Modules.pullback (s.cover.f i)).map f := by
    apply (SheafOfModules.freeHomEquiv
      ((Scheme.Modules.pullback (s.cover.f i)).obj N)).injective
    funext x
    exact (s.extendValues_generator N i (v.val i) x).trans
      (freeFppfSetModuleHomEquiv_apply D hD N hN f i x)
  change s.valuesOnTest N v.val i a d = _
  rw [s.valuesOnTest_eq_extend N v.val i a d, h,
    (Scheme.Modules.pullback a).map_comp, SheafOfModules.sectionsMap_comp]
  rfl
/-- The directly glued original-set value commutes with every coefficient
restriction on the splitting chart, with the actual module composition comparison. -/
theorem FppfSetSplitting.valuesOnTest_restrict {T : Scheme.{u}} {D : FppfSetCarrier T}
    (s : FppfSetSplitting D) (N : T.Modules)
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (i : s.cover.I₀) {Y Z : Scheme.{u}} (a : Y ⟶ s.cover.X i) (c : Z ⟶ Y)
    (d : ((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    SheafOfModules.sectionsMap
      ((Scheme.Modules.pullbackComp c a).inv.app
        ((Scheme.Modules.pullback (s.cover.f i)).obj N))
      (s.valuesOnTest N v i (c ≫ a)
        (((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.map
          (Over.homMk c : Over.mk (c ≫ a) ⟶ Over.mk a).op d)) =
    modulePullbackSection c ((Scheme.Modules.pullback a).obj
      ((Scheme.Modules.pullback (s.cover.f i)).obj N))
      (s.valuesOnTest N v i a d) := by
  let m : Over.mk (c ≫ a) ⟶ Over.mk a := Over.homMk c
  have h := congrFun ((s.split i).hom.val.naturality m.op) d
  change (s.split i).hom.val.app (op (Over.mk (c ≫ a)))
      (((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.map m.op d) =
    (((s.split i).hom.val.app (op (Over.mk a)) d).comap ⟨c, c.continuous⟩) at h
  change SheafOfModules.sectionsMap _ (locallyConstantModuleSection _ _ _) =
    modulePullbackSection c _ (locallyConstantModuleSection _ _ _)
  rw [locallyConstantModuleSection_map, modulePullbackSection_locallyConstant, h]
  congr 1
  funext x
  exact modulePullbackSection_comp_inv a c
    ((Scheme.Modules.pullback (s.cover.f i)).obj N) (v i x)

/-- Every original label value restricts by the actual section pullback map,
including nonflat coefficient changes and locally varying input labels. -/
theorem FppfSetValues.valueOnTest_restrict {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N : T.Modules) (hN : IsQuasiCoherentModule N)
    (v : FppfSetValues D hD N hN) (i : (D.splitting hD).cover.I₀)
    {Y Z : Scheme.{u}} (a : Y ⟶ (D.splitting hD).cover.X i) (c : Z ⟶ Y)
    (d : ((fppfTopology.overMapPullback (Type u) ((D.splitting hD).cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    SheafOfModules.sectionsMap
      ((Scheme.Modules.pullbackComp c a).inv.app
        ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).obj N))
      (FppfSetValues.valueOnTest D hD N hN v i (c ≫ a)
        (((fppfTopology.overMapPullback (Type u) ((D.splitting hD).cover.f i)).obj D).val.map
          (Over.homMk c : Over.mk (c ≫ a) ⟶ Over.mk a).op d)) =
    modulePullbackSection c ((Scheme.Modules.pullback a).obj
      ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).obj N))
      (FppfSetValues.valueOnTest D hD N hN v i a d) :=
  (D.splitting hD).valuesOnTest_restrict N v.val i a c d

/-- The free pullback comparison preserves directly glued original labels. -/
private theorem pullback_locallyConstant_generator {U Y : Scheme.{u}}
    (a : Y ⟶ U) (X : Type u) (l : LocallyConstant Y X) :
    SheafOfModules.sectionsMap (splitFreeModulePullbackIso a X).hom
      (locallyConstantModuleSection _ l (fun x => modulePullbackSection a
        (splitFreeModule U X) (SheafOfModules.freeSection (R := U.ringCatSheaf) x))) =
      locallyConstantModuleSection (splitFreeModule Y X) l
        (fun x => SheafOfModules.freeSection (R := Y.ringCatSheaf) x) := by
  rw [locallyConstantModuleSection_map]
  congr 1
  funext x
  exact splitFreeModulePullbackIso_section a x

/-- An actual section is recovered after applying the inverse of its comparison. -/
private theorem sectionsMap_inv_of_map_eq {Y : Scheme.{u}} {M N : Y.Modules}
    (e : M ≅ N) (x : M.sections) (y : N.sections)
    (h : SheafOfModules.sectionsMap e.hom x = y) :
    SheafOfModules.sectionsMap e.inv y = x := by
  rw [← h, ← SheafOfModules.sectionsMap_comp, e.hom_inv_id,
    SheafOfModules.sectionsMap_id]

/-- Original-set overlap changes a directly glued generator by the actual
locally varying set-sheaf map, on every test of the two splitting charts. -/
theorem FppfSetSplitting.labelGeneratorOnTest_changeLabel {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) {Y : Scheme.{u}}
    (q : Y ⟶ T) {i j : s.cover.I₀}
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q)
    (l : LocallyConstant Y (s.Label i)) :
    SheafOfModules.sectionsMap (s.moduleOverlapIso q a b ha hb).hom
      (s.labelGeneratorOnTest i a l) =
      s.labelGeneratorOnTest j b
        ((s.overlapIso q a b ha hb).hom.val.app (op (Over.mk (𝟙 Y))) l) := by
  change SheafOfModules.sectionsMap
    ((splitFreeModulePullbackIso a (s.Label i)).hom ≫
      splitSetFreeModuleMap Y (s.overlapIso q a b ha hb).hom.val ≫
      (splitFreeModulePullbackIso b (s.Label j)).inv)
    (locallyConstantModuleSection _ l _) = locallyConstantModuleSection _ _ _
  rw [SheafOfModules.sectionsMap_comp, SheafOfModules.sectionsMap_comp,
    pullback_locallyConstant_generator a (s.Label i) l,
    splitSetFreeModuleMap_locallyConstant Y (s.overlapIso q a b ha hb).hom.val l]
  exact sectionsMap_inv_of_map_eq (splitFreeModulePullbackIso b (s.Label j)) _ _
    (pullback_locallyConstant_generator b (s.Label j) _)

/-- Forget a square of pulled-back quasi-coherent modules while its four
objects and its two chart morphisms are still arbitrary. -/
private theorem forgetPullbackSquare {U V W : Scheme.{u}} (a : W ⟶ U) (b : W ⟶ V)
    {A B : quasiCoherentModulesPseudofunctor.obj (.mk (op U))}
    {C D : quasiCoherentModulesPseudofunctor.obj (.mk (op V))}
    (m : A ⟶ B) (n : C ⟶ D)
    (x : (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.obj A ⟶
      (quasiCoherentModulesPseudofunctor.map b.op.toLoc).toFunctor.obj C)
    (y : (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.obj B ⟶
      (quasiCoherentModulesPseudofunctor.map b.op.toLoc).toFunctor.obj D)
    (h : (quasiCoherentModulesPseudofunctor.map a.op.toLoc).toFunctor.map m ≫ y =
      x ≫ (quasiCoherentModulesPseudofunctor.map b.op.toLoc).toFunctor.map n)
    (y' : (Scheme.Modules.pullback a).obj B.obj ⟶ (Scheme.Modules.pullback b).obj D.obj)
    (hy : y.hom = y') :
    (Scheme.Modules.pullback a).map m.hom ≫ y' = x.hom ≫ (Scheme.Modules.pullback b).map n.hom := by
  subst y'
  exact congrArg (fun f => f.hom) h

/-- Identify canonical descent transitions by identifying their coefficient
objects before applying the chart comparisons. -/
private theorem canonicalTransition_congr {T Y : Scheme.{u}} (cover : FppfCover.{u,u} T)
    {M M' : quasiCoherentModulesPseudofunctor.obj (.mk (op T))} (h : M = M')
    (q : Y ⟶ T) {i j : cover.I₀} (a : Y ⟶ cover.X i) (b : Y ⟶ cover.X j)
    (ha : a ≫ cover.f i = q) (hb : b ≫ cover.f j = q) :
    HEq ((((fppfModuleComparison cover).obj M).hom q a b ha hb).hom)
      ((((fppfModuleComparison cover).obj M').hom q a b ha hb).hom) := by
  cases h
  rfl

/-- The original value-compatibility predicate reads as an actual module-sheaf
square, with the source transition generated by the original set-sheaf overlap. -/
theorem FppfSetSplitting.ValuesCompatible.overlap {T : Scheme.{u}}
    {D : FppfSetCarrier T} {s : FppfSetSplitting D} {N : T.Modules}
    {hN : IsQuasiCoherentModule N}
    {v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections}
    (hv : s.ValuesCompatible N hN v) {Y : Scheme.{u}}
    (q : Y ⟶ T) {i j : s.cover.I₀}
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q) :
    (Scheme.Modules.pullback a).map (s.extendValues N i (v i)) ≫
      (((fppfModuleComparison s.cover).obj
        (⟨N, hN⟩ : quasiCoherentModulesPseudofunctor.obj (.mk (op T)))).hom q a b ha hb).hom =
    (s.moduleOverlapIso q a b ha hb).hom ≫
      (Scheme.Modules.pullback b).map (s.extendValues N j (v j)) := by
  subst q
  refine forgetPullbackSquare a b _ _ _ _ (hv _ a b rfl hb) _ ?_
  apply eq_of_heq
  refine canonicalTransition_congr s.cover (M' := ⟨N, hN⟩) ?_ _ a b rfl hb
  rfl

/-- Independent label values agree under the actual original set-label change,
with the actual target coefficient comparison, before invoking a quantity Hom. -/
theorem FppfSetSplitting.labelValues_changeLabel {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (N : T.Modules)
    (hN : IsQuasiCoherentModule N)
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (hv : s.ValuesCompatible N hN v) {Y : Scheme.{u}}
    (q : Y ⟶ T) {i j : s.cover.I₀}
    (a : Y ⟶ s.cover.X i) (b : Y ⟶ s.cover.X j)
    (ha : a ≫ s.cover.f i = q) (hb : b ≫ s.cover.f j = q)
    (l : LocallyConstant Y (s.Label i)) :
    SheafOfModules.sectionsMap
      ((((fppfModuleComparison s.cover).obj
        (⟨N, hN⟩ : quasiCoherentModulesPseudofunctor.obj (.mk (op T)))).hom q a b ha hb).hom)
      (locallyConstantModuleSection
        ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback (s.cover.f i)).obj N)) l
        (fun x => modulePullbackSection a
          ((Scheme.Modules.pullback (s.cover.f i)).obj N) (v i x))) =
    locallyConstantModuleSection
      ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (s.cover.f j)).obj N))
      ((s.overlapIso q a b ha hb).hom.val.app (op (Over.mk (𝟙 Y))) l)
      (fun x => modulePullbackSection b
        ((Scheme.Modules.pullback (s.cover.f j)).obj N) (v j x)) := by
  rw [s.labelValues_eq_extend N v i a l, ← SheafOfModules.sectionsMap_comp,
    hv.overlap q a b ha hb, SheafOfModules.sectionsMap_comp,
    s.labelGeneratorOnTest_changeLabel q a b ha hb l]
  exact (s.labelValues_eq_extend N v j b _).symm

/-- Direct original-set value gluing commutes with postcomposition of its
coefficient sections, before using a descended quantity-module Hom. -/
private theorem FppfSetSplitting.valuesOnTest_postcompose {T : Scheme.{u}}
    {D : FppfSetCarrier T} (s : FppfSetSplitting D) (N N' : T.Modules) (f : N ⟶ N')
    (v : ∀ i, s.Label i → ((Scheme.Modules.pullback (s.cover.f i)).obj N).sections)
    (i : s.cover.I₀) {Y : Scheme.{u}} (a : Y ⟶ s.cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) (s.cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    s.valuesOnTest N' (fun i x => SheafOfModules.sectionsMap
      ((Scheme.Modules.pullback (s.cover.f i)).map f) (v i x)) i a d =
    SheafOfModules.sectionsMap
      ((Scheme.Modules.pullback a).map ((Scheme.Modules.pullback (s.cover.f i)).map f))
      (s.valuesOnTest N v i a d) := by
  change locallyConstantModuleSection _ _ _ =
    SheafOfModules.sectionsMap _ (locallyConstantModuleSection _ _ _)
  rw [locallyConstantModuleSection_map]
  congr 1
  funext x
  exact (modulePullbackSection_map a
    ((Scheme.Modules.pullback (s.cover.f i)).map f) (v i x)).symm

/-- The arbitrary-value correspondence is natural on every actual original
set section, with directly postcomposed values and actual coefficient restriction. -/
theorem FppfSetValues.valueOnTest_postcompose {T : Scheme.{u}} (D : FppfSetCarrier T)
    (hD : D.IsLocallySplit) (N N' : T.Modules)
    (hN : IsQuasiCoherentModule N) (hN' : IsQuasiCoherentModule N') (f : N ⟶ N')
    (v : FppfSetValues D hD N hN) (i : (D.splitting hD).cover.I₀)
    {Y : Scheme.{u}} (a : Y ⟶ (D.splitting hD).cover.X i)
    (d : ((fppfTopology.overMapPullback (Type u) ((D.splitting hD).cover.f i)).obj D).val.obj
      (op (Over.mk a))) :
    FppfSetValues.valueOnTest D hD N' hN'
      (FppfSetValues.postcompose D hD N N' hN hN' f v) i a d =
    SheafOfModules.sectionsMap
      ((Scheme.Modules.pullback a).map
        ((Scheme.Modules.pullback ((D.splitting hD).cover.f i)).map f))
      (FppfSetValues.valueOnTest D hD N hN v i a d) := by
  let s := D.splitting hD
  have h : (FppfSetValues.postcompose D hD N N' hN hN' f v).val =
      fun i x => SheafOfModules.sectionsMap
        ((Scheme.Modules.pullback (s.cover.f i)).map f) (v.val i x) := by
    funext i x
    exact FppfSetValues.postcompose_apply D hD N N' hN hN' f v i x
  change s.valuesOnTest N' _ i a d = _
  rw [h]
  exact s.valuesOnTest_postcompose N N' f v.val i a d

end SHIGURE.StackQuantities
