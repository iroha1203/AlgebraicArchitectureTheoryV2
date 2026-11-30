import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleAmbientRecovery

/-! # Natural descended maps into an original Cartesian ambient module -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SHIGURE.StackQuantities
open StackModuleAtlasActionConstruction
open CategoryTheory.Bicategory
universe u
/-- The quasi-coherent module pseudofunctor retains the descent-category objects. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}
/-- The native module pseudofunctor supplies ordinary pullback and fiber comparisons. -/
private abbrev R : StackGeometry.SchemePF.{u} :=
  Scheme.Modules.pseudofunctor.comp Adj.forget₁

/-- Native pseudofunctor action on morphisms is the actual scheme-module pullback. -/
private theorem module_map {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} (m : M ⟶ N) :
    (R.map f.op.toLoc).toFunctor.map m = (Scheme.Modules.pullback f).map m := rfl

/-- Forgetting quasi-coherence commutes with pullback of a module morphism. -/
private theorem forget_map {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : Q.obj (.mk (op X))} (m : M ⟶ N) :
    ((Q.map f.op.toLoc).toFunctor.map m).hom =
      (R.map f.op.toLoc).toFunctor.map m.hom := rfl

/-- Combines two recovery factorizations with the intervening action square. -/
private theorem composite_frame_square {C : Type*} [Category C]
    {A₀ A₁ B₀ B₁ D L₀ L₁ W : C}
    (c : A₀ ⟶ A₁) (d : B₁ ⟶ B₀)
    (u : A₀ ⟶ B₀) (s : A₁ ⟶ B₁) (l : A₁ ⟶ L₀) (e : L₀ ⟶ B₁)
    (χ : A₀ ⟶ D) (lt : D ⟶ L₁) (e' : L₁ ⟶ W) (η : D ⟶ W)
    (act : L₀ ⟶ L₁) (τ : B₀ ⟶ W)
    (hu : u = c ≫ s ≫ d) (hs : s = l ≫ e)
    (ht : η = lt ≫ e') (hc : χ ≫ lt = c ≫ l ≫ act)
    (ha : act ≫ e' = e ≫ d ≫ τ) : u ≫ τ = χ ≫ η := by
  rw [hu, hs, ht]
  simp only [Category.assoc]
  rw [← ha, ← Category.assoc χ lt e', hc]
  simp only [Category.assoc]

/-- Forgetting a full-subcategory comparison preserves the five chart
maps, with the two base-change maps identified separately. -/
private theorem forget_comparison_frame {C : Type*} [Category C] (P : ObjectProperty C)
    {U V W X Z : P.FullSubcategory} (a : U ⟶ V) (b : V ⟶ Z)
    (c : U ⟶ W) (d : W ⟶ X) (e : X ⟶ Z) (h : a ≫ b = c ≫ d ≫ e)
    {a' : U.obj ⟶ V.obj} {c' : U.obj ⟶ W.obj}
    (ha : a.hom = a') (hc : c.hom = c') :
    a' ≫ b.hom = c' ≫ d.hom ≫ e.hom := by
  subst a'
  subst c'
  exact congrArg (fun m => m.hom) h

/-- Expresses a naturality square in inverse frames for comparing iterated pullbacks. -/
private theorem inverse_naturality {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {M N : C} (m : M ⟶ N) :
    G.map m = e.inv.app M ≫ F.map m ≫ e.hom.app N := by
  rw [e.hom.naturality]
  simp only [Iso.inv_hom_id_app_assoc]



/-- The fiber-product cover refines both genuine lifting covers used for recovery. -/
private def ambientCommonCover {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    FppfCover.{u,u} T := by
  letI : MorphismProperty.IsMultiplicative
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    { id_mem := fun _ => inferInstance }
  exact c.inter d

/-- The first refinement projection selects the pulled-back source lifting chart. -/
private def ambientCommonCoverFst {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (ambientCommonCover c d).toPreZeroHypercover.Hom c.toPreZeroHypercover :=
  PreZeroHypercover.interFst _ _

/-- The second refinement projection selects the target lifting chart. -/
private def ambientCommonCoverSnd {T : Scheme.{u}} (c d : FppfCover.{u,u} T) :
    (ambientCommonCover c d).toPreZeroHypercover.Hom d.toPreZeroHypercover :=
  PreZeroHypercover.interSnd _ _



namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {T T' : CoGrothendieck F} (s : StackAtlasLocalLifts F x T)
    (t : StackAtlasLocalLifts F x T') (f : T' ⟶ T) [IsIso f.fiber]

/-- The recovered quasi-coherent comparison has the original module recovery map underneath. -/
private theorem recovery_hom :
    (E.atlasModuleIso hQC hCart hCoh hF x s).hom =
      (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom.hom := rfl

/-- Project the comparison of linear frames before specializing its atlas action. -/
private theorem native_comparison_frame (B : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T'.base) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f.base).X i) (ha : a ≫ (s.cover.pullback₁ f.base).f i = q)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q)
    (r₁ r₀ : Y ⟶ X) (hr₁ : (a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i = r₁)
    (hr₀ : b ≫ t.leg j = r₀) :
    (R.map q.op.toLoc).toFunctor.map (s.comparisonAlong t B f).hom.hom ≫
      (t.linearTestIsoAt B q j b hb r₀ hr₀).hom.hom =
    (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc).inv.toNatTrans.app
      (s.descendedModule B).obj ≫
      (s.linearTestIsoAt B (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁).hom.hom ≫
      (B.hom r₁ r₀ (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀).hom).hom :=
  forget_comparison_frame (quasiCoherentModulesProperty.prop (.mk (op Y)))
    _ _ _ _ _ (s.comparisonAlong_linearTestAt t B f q i a ha j b hb r₁ r₀ hr₁ hr₀)
    (forget_map q _) (forget_comp_inv f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc
      rfl (s.descendedModule B))

/-- The triangle for the recovered action depends only on the two structural
isomorphisms and their composite through the test arrow. -/
private theorem recovery_action_triangle
    {Y : Scheme.{u}} (q : Y ⟶ T'.base) (r₁ r₀ : Y ⟶ X)
    (β₁ : (F.map r₁.op.toLoc).toFunctor.obj x ≅ (F.map (q ≫ f.base).op.toLoc).toFunctor.obj T.fiber)
    (β₀ : (F.map r₀.op.toLoc).toFunctor.obj x ≅ (F.map q.op.toLoc).toFunctor.obj T'.fiber)
    (γ : (F.map r₁.op.toLoc).toFunctor.obj x ≅ (F.map r₀.op.toLoc).toFunctor.obj x)
    (hγ : γ = β₁ ≪≫ (stackPullFiberIso f q (q ≫ f.base) rfl).symm ≪≫ β₀.symm) :
    ((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom r₁ r₀ γ.hom).hom ≫
      AtlasAmbientRecovery.crossHom E hCart hCoh x T'.fiber r₀ q β₀.hom =
      AtlasAmbientRecovery.crossHom E hCart hCoh x T.fiber r₁ (q ≫ f.base) β₁.hom ≫
        (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc).hom.toNatTrans.app
          (E.module T) ≫ (R.map q.op.toLoc).toFunctor.map (E.transition f) := by
  subst γ
  rw [originalAction_cross]
  exact AtlasAmbientRecovery.crossHom_structural_triangle E hCart hCoh x f q r₁ r₀ β₁ β₀

/-- On any test refining both lifting covers, the comparison factors through
the two linear frames and the mixed structural action. -/
private theorem recovery_comparison_on_test
    {Y : Scheme.{u}} (q : Y ⟶ T'.base) (i : s.cover.I₀)
    (a : Y ⟶ (s.cover.pullback₁ f.base).X i) (ha : a ≫ (s.cover.pullback₁ f.base).f i = q)
    (j : t.cover.I₀) (b : Y ⟶ t.cover.X j) (hb : b ≫ t.cover.f j = q) :
    (R.map q.op.toLoc).toFunctor.map
      ((R.map f.base.op.toLoc).toFunctor.map (E.atlasModuleIso hQC hCart hCoh hF x s).hom) ≫
    (R.map q.op.toLoc).toFunctor.map (E.transition f) =
      (R.map q.op.toLoc).toFunctor.map
        (s.comparisonAlong t (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) f).hom.hom ≫
      (R.map q.op.toLoc).toFunctor.map (E.atlasModuleIso hQC hCart hCoh hF x t).hom := by
  let r₁ := (a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i
  let r₀ := b ≫ t.leg j
  have hr₁ : (a ≫ s.cover.pullbackHom f.base i) ≫ s.leg i = r₁ := rfl
  have hr₀ : b ≫ t.leg j = r₀ := rfl
  let B := StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x
  have hηs := s.atlasModuleIso_linearTestAt E hQC hCart hCoh hF
    (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁
  have hηt := t.atlasModuleIso_linearTestAt E hQC hCart hCoh hF q j b hb r₀ hr₀
  have hχ := s.native_comparison_frame t f B q i a ha j b hb r₁ r₀ hr₁ hr₀
  have hA' := recovery_action_triangle (x := x) E hQC hCart hCoh hF f q r₁ r₀
    (s.comparisonOnTest (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁)
    (t.comparisonOnTest q j b hb r₀ hr₀)
    (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀) rfl
  have hu := inverse_naturality
    (Cat.Hom.toNatIso (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc))
    (E.atlasModuleIso hQC hCart hCoh hF x s).hom
  let ci : (Scheme.Modules.pullback q).obj
      ((Scheme.Modules.pullback f.base).obj (s.descendedModule B).obj) ⟶
      (Scheme.Modules.pullback (q ≫ f.base)).obj (s.descendedModule B).obj :=
    (R.mapComp' f.base.op.toLoc q.op.toLoc
      (q ≫ f.base).op.toLoc).inv.toNatTrans.app (s.descendedModule B).obj
  let dh : (Scheme.Modules.pullback (q ≫ f.base)).obj (E.module T) ⟶
      (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f.base).obj (E.module T)) :=
    (R.mapComp' f.base.op.toLoc q.op.toLoc
      (q ≫ f.base).op.toLoc).hom.toNatTrans.app (E.module T)
  let u : (Scheme.Modules.pullback q).obj
      ((Scheme.Modules.pullback f.base).obj (s.descendedModule B).obj) ⟶
      (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f.base).obj (E.module T)) :=
    (R.map q.op.toLoc).toFunctor.map
      ((R.map f.base.op.toLoc).toFunctor.map (E.atlasModuleIso hQC hCart hCoh hF x s).hom)
  let v : (Scheme.Modules.pullback (q ≫ f.base)).obj (s.descendedModule B).obj ⟶
      (Scheme.Modules.pullback (q ≫ f.base)).obj (E.module T) :=
    (R.map (q ≫ f.base).op.toLoc).toFunctor.map (E.atlasModuleIso hQC hCart hCoh hF x s).hom
  let ls : (Scheme.Modules.pullback (q ≫ f.base)).obj (s.descendedModule B).obj ⟶
      (Scheme.Modules.pullback r₁).obj (E.module ⟨X,x⟩) :=
    (s.linearTestIsoAt B (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁).hom.hom
  let es := AtlasAmbientRecovery.crossHom E hCart hCoh x T.fiber r₁ (q ≫ f.base)
    (s.comparisonOnTest (q ≫ f.base) i (a ≫ s.cover.pullbackHom f.base i)
        (by rw [Category.assoc, s.cover.pullbackHom_map f.base i, ← Category.assoc, ha]) r₁ hr₁).hom
  let ch : (Scheme.Modules.pullback q).obj
      ((Scheme.Modules.pullback f.base).obj (s.descendedModule B).obj) ⟶
      (Scheme.Modules.pullback q).obj (t.descendedModule B).obj :=
    (R.map q.op.toLoc).toFunctor.map (s.comparisonAlong t B f).hom.hom
  let lt : (Scheme.Modules.pullback q).obj (t.descendedModule B).obj ⟶
      (Scheme.Modules.pullback r₀).obj (E.module ⟨X,x⟩) :=
    (t.linearTestIsoAt B q j b hb r₀ hr₀).hom.hom
  let et := AtlasAmbientRecovery.crossHom E hCart hCoh x T'.fiber r₀ q
    (t.comparisonOnTest q j b hb r₀ hr₀).hom
  let eta : (Scheme.Modules.pullback q).obj (t.descendedModule B).obj ⟶
      (Scheme.Modules.pullback q).obj (E.module T') :=
    (R.map q.op.toLoc).toFunctor.map (E.atlasModuleIso hQC hCart hCoh hF x t).hom
  let act : (Scheme.Modules.pullback r₁).obj (E.module ⟨X,x⟩) ⟶
      (Scheme.Modules.pullback r₀).obj (E.module ⟨X,x⟩) :=
    (B.hom r₁ r₀ (s.comparisonAlongCrossAt t f q i a ha j b hb r₁ r₀ hr₁ hr₀).hom).hom
  let tau : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f.base).obj (E.module T)) ⟶
      (Scheme.Modules.pullback q).obj (E.module T') :=
    (R.map q.op.toLoc).toFunctor.map (E.transition f)
  have hu' : u = ci ≫ v ≫ dh := hu
  have hs' : v = ls ≫ es := hηs
  have ht' : eta = lt ≫ et := hηt
  have hc' : ch ≫ lt = ci ≫ ls ≫ act := hχ
  have ha' : act ≫ et = es ≫ dh ≫ tau := hA'
  change u ≫ tau = ch ≫ eta
  with_reducible exact composite_frame_square (C := Y.Modules) ci dh u v ls es ch lt et eta act tau hu' hs' ht' hc' ha'


/-- Recovery of an original Cartesian module commutes with every
actual structural arrow and every genuine pair of local lifting covers. -/
theorem atlasQuasiCoherentModuleIso_comparisonAlong :
    (Q.map f.base.op.toLoc).toFunctor.map
        (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom ≫
      ObjectProperty.homMk (E.transition f) =
    (s.comparisonAlong t (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) f).hom ≫
      (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x t).hom := by
  let c := s.cover.pullback₁ f.base
  let d := t.cover
  let cover := ambientCommonCover c d
  let p₁ := ambientCommonCoverFst c d
  let p₀ := ambientCommonCoverSnd c d
  apply atlasFppfModule_hom_ext cover
  intro z
  let Y : Scheme.{u} := cover.X z
  let q : Y ⟶ T'.base := cover.f z
  let i := p₁.s₀ z
  let a := p₁.h₀ z
  have ha : a ≫ (s.cover.pullback₁ f.base).f i = q := p₁.w₀ z
  let j := p₀.s₀ z
  let b := p₀.h₀ z
  have hb : b ≫ t.cover.f j = q := p₀.w₀ z
  apply ObjectProperty.hom_ext
  simp only [CategoryTheory.Functor.map_comp]
  exact s.recovery_comparison_on_test E hQC hCart hCoh hF t f q i a ha j b hb

/-- The native recovery maps have the same arbitrary-pullback square. -/
theorem atlasModuleIso_comparisonAlong :
    (Scheme.Modules.pullback f.base).map (E.atlasModuleIso hQC hCart hCoh hF x s).hom ≫
      E.transition f =
    (s.comparisonAlong t (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) f).hom.hom ≫
      (E.atlasModuleIso hQC hCart hCoh hF x t).hom := by
  have hn := congrArg (fun m => m.hom)
    (s.atlasQuasiCoherentModuleIso_comparisonAlong E hQC hCart hCoh hF t f)
  change ((Q.map f.base.op.toLoc).toFunctor.map
    (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom).hom ≫ E.transition f = _ at hn
  rw [forget_map, module_map] at hn
  dsimp only at hn
  rw [s.recovery_hom E hQC hCart hCoh hF, t.recovery_hom E hQC hCart hCoh hF]
  exact hn

/-- Descending an equivariant original atlas map into an original
Cartesian ambient module commutes with arbitrary actual test arrows. -/
theorem ambientQCMap_comparisonAlong {A : StackAtlasModuleAction F x}
    (m : StackAtlasModuleAction.Hom A
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)) :
    (Q.map f.base.op.toLoc).toFunctor.map (s.ambientQCMap E hQC hCart hCoh hF m) ≫
      ObjectProperty.homMk (E.transition f) =
    (s.comparisonAlong t A f).hom ≫ t.ambientQCMap E hQC hCart hCoh hF m := by
  have hm := s.descendedMap_comparisonAlong t m f
  have hη := s.atlasQuasiCoherentModuleIso_comparisonAlong E hQC hCart hCoh hF t f
  dsimp only [ambientQCMap]
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hη,
    ← Category.assoc, hm, Category.assoc]

/-- The source-to-ambient map keeps its whole native source on every
scheme pullback, including nonflat structural maps. -/
theorem ambientMap_comparisonAlong {A : StackAtlasModuleAction F x}
    (m : StackAtlasModuleAction.Hom A
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)) :
    (Scheme.Modules.pullback f.base).map (s.ambientMap E hQC hCart hCoh hF m) ≫
      E.transition f =
    (s.comparisonAlong t A f).hom.hom ≫ t.ambientMap E hQC hCart hCoh hF m := by
  have hm := congrArg (fun m => m.hom)
    (s.ambientQCMap_comparisonAlong E hQC hCart hCoh hF t f m)
  change ((Q.map f.base.op.toLoc).toFunctor.map
    (s.ambientQCMap E hQC hCart hCoh hF m)).hom ≫ E.transition f = _ at hm
  rw [forget_map, module_map] at hm
  dsimp only at hm
  dsimp only [ambientMap]
  simp only [ObjectProperty.ι_map]
  exact hm

end StackAtlasLocalLifts

namespace StackAtlasModuleAction
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} (A : StackAtlasModuleAction F x)
    (atlas : StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent)
    (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    (m : Hom A (ofModuleOnStackData E hQC hCart hCoh hF x))

/-- An original equivariant atlas map gives a native map from its
actual descended family into the original ambient module on every test. -/
def ambientTestMap (T : CoGrothendieck F) :
    (A.moduleOnStackData atlas hF).module T ⟶ E.module T :=
  (testLifts atlas T).ambientMap E hQC hCart hCoh hF m

/-- These actual source-to-ambient maps are natural for every stack-test
arrow. Their source is the original descended module family. -/
theorem ambientTestMap_naturality {T T' : CoGrothendieck F} (f : T' ⟶ T) :
    (Scheme.Modules.pullback f.base).map (A.ambientTestMap atlas E hQC hCart hCoh hF m T) ≫
      E.transition f =
    (A.moduleOnStackData atlas hF).transition f ≫
      A.ambientTestMap atlas E hQC hCart hCoh hF m T' := by
  letI := hF T'.base
  have hn := (testLifts atlas T).ambientMap_comparisonAlong E hQC hCart hCoh hF
    (testLifts atlas T') f m
  rw [← A.testComparisonIso_eq_comparisonAlong atlas hF f] at hn
  dsimp only [ambientTestMap, moduleOnStackData, transitionIso, testModule]
  simp only [CategoryTheory.Functor.mapIso_hom, ObjectProperty.ι_map]
  exact hn

/-- The chosen-cover map retains the original equivariant map in every
actual descent component. -/
theorem ambientTestMap_local (T : CoGrothendieck F) (i : (testLifts atlas T).cover.I₀) :
    (Scheme.Modules.pullback ((testLifts atlas T).cover.f i)).map
        (A.ambientTestMap atlas E hQC hCart hCoh hF m T) =
      (((testLifts atlas T).descendedModuleComparison A).hom.hom i).hom ≫
        (Scheme.Modules.pullback ((testLifts atlas T).leg i)).map m.hom.hom ≫
          ((E.atlasDescentIso hQC hCart hCoh hF x (testLifts atlas T)).hom.hom i).hom := by
  have hn := congrArg (fun m => m.hom)
    ((testLifts atlas T).ambientQCMap_local E hQC hCart hCoh hF m i)
  change ((Q.map ((testLifts atlas T).cover.f i).op.toLoc).toFunctor.map
    ((testLifts atlas T).ambientQCMap E hQC hCart hCoh hF m)).hom =
    (((testLifts atlas T).descendedModuleComparison A).hom.hom i).hom ≫
      ((Q.map ((testLifts atlas T).leg i).op.toLoc).toFunctor.map m.hom).hom ≫
        ((E.atlasDescentIso hQC hCart hCoh hF x (testLifts atlas T)).hom.hom i).hom at hn
  simp only [forget_map, module_map] at hn
  dsimp only [ambientTestMap, StackAtlasLocalLifts.ambientMap, moduleOnStackData, testModule]
  simp only [ObjectProperty.ι_map]
  exact hn

end StackAtlasModuleAction

end SHIGURE.SchemeDescent
