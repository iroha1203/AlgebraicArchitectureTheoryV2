import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualRelationArrows
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualQCSourceFrames
import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasActionStructuralComparisons

/-! # The original ambient module diagram on a relation cover

Native pullback frames and the original structural arrows determine the
ambient relation square. Only the original Cartesian coherent module and
the given geometric factorizations are inputs.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualRelationAmbient
open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SchemeDescent
open ResidualQCSourceFrames (nativeModules)
universe u

/-- The native flexible comparison is the actual pullback congruence followed by composition. -/
private theorem native_mapComp'_hom {X Y W : Scheme.{u}} (p : Y ⟶ X)
    (g : W ⟶ Y) (q : W ⟶ X) (h : g ≫ p = q) (M : X.Modules) :
    (nativeModules.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
      (congrArg (fun k => k.op.toLoc) h)).hom.toNatTrans.app M =
      (Scheme.Modules.pullbackCongr h.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp g p).inv.app M := by
  subst q
  have eq : nativeModules.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl =
      nativeModules.mapComp p.op.toLoc g.op.toLoc := nativeModules.mapComp'_eq_mapComp p.op.toLoc g.op.toLoc
  rw [eq]
  change (Scheme.Modules.pullbackComp g p).inv.app M =
    𝟙 _ ≫ (Scheme.Modules.pullbackComp g p).inv.app M
  exact (Category.id_comp _).symm

/-- Taking the component of an iteration frame is computed before any native pseudofunctor is inserted. -/
private theorem iterationFrame_hom_generic {C : Type*} [Category* C]
    (Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X Y U W : C}
    (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s) (M : Q.obj (.mk (op X))) :
    (ResidualSourceFrames.iterationFrame Q s w f l fac).hom.app M =
      (Q.mapComp' s.op.toLoc w.op.toLoc (w ≫ s).op.toLoc rfl).inv.toNatTrans.app M ≫
        (Q.mapComp' f.op.toLoc l.op.toLoc (w ≫ s).op.toLoc
          (congrArg (fun k => k.op.toLoc) fac)).hom.toNatTrans.app M := rfl

/-- The inverse native composition comparison is the original forward pullback comparison. -/
private theorem native_mapComp_inv_app {X Y W : Scheme.{u}} (p : Y ⟶ X)
    (g : W ⟶ Y) (M : X.Modules) :
    (nativeModules.mapComp p.op.toLoc g.op.toLoc).inv.toNatTrans.app M =
      (Scheme.Modules.pullbackComp g p).hom.app M := rfl

/-- A native iteration frame retains the actual equality of its two composite scheme maps. -/
private theorem native_iterationFrame_hom {X Y U W : Scheme.{u}}
    (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s) (M : X.Modules) :
    (ResidualSourceFrames.iterationFrame nativeModules s w f l fac).hom.app M =
      (Scheme.Modules.pullbackComp w s).hom.app M ≫
        (Scheme.Modules.pullbackCongr fac.symm).hom.app M ≫
          (Scheme.Modules.pullbackComp l f).inv.app M := by
  rewrite [iterationFrame_hom_generic]
  have eq : nativeModules.mapComp' s.op.toLoc w.op.toLoc (w ≫ s).op.toLoc rfl =
      nativeModules.mapComp s.op.toLoc w.op.toLoc := nativeModules.mapComp'_eq_mapComp s.op.toLoc w.op.toLoc
  rewrite [eq, native_mapComp'_hom f l (w ≫ s) fac M, native_mapComp_inv_app]
  rfl

/-- Opposite native pullback congruences cancel at an ordinary module. -/
private theorem pullbackCongr_symm_cancel {X W : Scheme.{u}} {a b : W ⟶ X}
    (h : a = b) (M : X.Modules) :
    (Scheme.Modules.pullbackCongr h.symm).hom.app M ≫
      (Scheme.Modules.pullbackCongr h).hom.app M = 𝟙 _ := by
  cases h
  exact Category.id_comp _

/-- Equality of structural arrows transports their actual transitions along the native base equality. -/
private theorem transition_congr {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) {T S : CoGrothendieck F} {a b : S ⟶ T} (equal : a = b) :
    (Scheme.Modules.pullbackCongr (congrArg CoGrothendieck.Hom.base equal)).hom.app (E.module T) ≫
      E.transition b = E.transition a := by
  cases equal
  exact Category.id_comp _

/-- The original composition equation normalizes an ambient frame along any actual structural factor. -/
private theorem frame_transition {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCoh : E.IsCoherent)
    {X Y U W : Scheme.{u}} (x : F.obj (.mk (op X))) (z : F.obj (.mk (op W)))
    (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s)
    (γ : z ⟶ (F.map l.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
    (β : z ⟶ (F.map (w ≫ s).op.toLoc).toFunctor.obj x)
    (equal : (⟨l, γ⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶ CoGrothendieck.domainCartesianLift x f) ≫
      CoGrothendieck.cartesianLift x f =
      (⟨w ≫ s, β⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶ ⟨X,x⟩)) :
    (ResidualSourceFrames.iterationFrame nativeModules s w f l fac).hom.app (E.module ⟨X,x⟩) ≫
      (Scheme.Modules.pullback l).map (E.transition (CoGrothendieck.cartesianLift x f)) ≫
        E.transition (⟨l, γ⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶ CoGrothendieck.domainCartesianLift x f) =
      (Scheme.Modules.pullbackComp w s).hom.app (E.module ⟨X,x⟩) ≫
        E.transition (⟨w ≫ s, β⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶ ⟨X,x⟩) := by
  have he := transition_congr E equal
  have he' : (Scheme.Modules.pullbackCongr fac).hom.app (E.module ⟨X,x⟩) ≫
      E.transition (⟨w ≫ s, β⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶ ⟨X,x⟩) =
      E.transition ((⟨l, γ⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶
        CoGrothendieck.domainCartesianLift x f) ≫ CoGrothendieck.cartesianLift x f) := he
  have hc : E.transition ((⟨l, γ⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶
      CoGrothendieck.domainCartesianLift x f) ≫ CoGrothendieck.cartesianLift x f) =
      (Scheme.Modules.pullbackComp l f).inv.app (E.module ⟨X,x⟩) ≫
        (Scheme.Modules.pullback l).map (E.transition (CoGrothendieck.cartesianLift x f)) ≫
          E.transition (⟨l, γ⟩ : (⟨W,z⟩ : CoGrothendieck F) ⟶
            CoGrothendieck.domainCartesianLift x f) := hCoh.2 _ _
  rw [native_iterationFrame_hom]
  simp only [Category.assoc]
  rw [← hc, ← he', ← Category.assoc
    ((Scheme.Modules.pullbackCongr fac.symm).hom.app (E.module ⟨X,x⟩)),
    pullbackCongr_symm_cancel, Category.id_comp]

/-- The original action pullback law gives its native comparison before any concrete module datum is inserted. -/
private theorem action_pullback_comparison {F : StackGeometry.SchemePF.{u}}
    {X Y W : Scheme.{u}} {x : F.obj (.mk (op X))} (B : StackAtlasModuleAction F x)
    (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (w : W ⟶ Y) :
    (Scheme.Modules.pullback w).map ((B.hom a b α).hom) ≫
      (Scheme.Modules.pullbackComp w b).hom.app B.module.obj =
    (Scheme.Modules.pullbackComp w a).hom.app B.module.obj ≫
      (B.hom (w ≫ a) (w ≫ b) (pullHom α w (w ≫ a) (w ≫ b) rfl rfl)).hom := by
  have h := congrArg (fun m => m.hom) (B.pullHom_hom a b α w (w ≫ a) (w ≫ b) rfl rfl)
  change (pullHom (B.hom a b α) w (w ≫ a) (w ≫ b) rfl rfl).hom =
    (B.hom (w ≫ a) (w ≫ b) (pullHom α w (w ≫ a) (w ≫ b) rfl rfl)).hom at h
  have h' := quasiCoherentPullHom_forget (B.hom a b α) w (w ≫ a) (w ≫ b) rfl rfl
  change (pullHom (B.hom a b α) w (w ≫ a) (w ≫ b) rfl rfl).hom = _ at h'
  rw [h] at h'
  have hn : (Scheme.Modules.pullbackComp w a).inv.app B.module.obj ≫
      (Scheme.Modules.pullback w).map ((B.hom a b α).hom) ≫
        (Scheme.Modules.pullbackComp w b).hom.app B.module.obj =
      (B.hom (w ≫ a) (w ≫ b) (pullHom α w (w ≫ a) (w ≫ b) rfl rfl)).hom := by
    simpa only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
      NatTrans.id_app, Category.id_comp, Category.comp_id] using h'.symm
  exact (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp w a).app B.module.obj)).mp hn

/-- Original Cartesian transitions and the actual relation arrows force the ambient frame square. -/
theorem relationAmbientFrame_comm {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian)
    (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y W Xi Xj : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ≅ (F.map b.op.toLoc).toFunctor.obj x)
    (u : W ⟶ Y) (fi : Xi ⟶ X) (fj : Xj ⟶ X) (l : W ⟶ Xi) (r : W ⟶ Xj)
    (hl : l ≫ fi = u ≫ a) (hr : r ≫ fj = u ≫ b) :
    (Scheme.Modules.pullback u).map
        (((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α.hom).hom) ≫
      (ResidualSourceFrames.iterationFrame nativeModules b u fj r hr).hom.app (E.module ⟨X,x⟩) ≫
        (Scheme.Modules.pullback r).map (E.transition (CoGrothendieck.cartesianLift x fj)) ≫
          E.transition (ResidualRelationArrows.rightArrow x a b α u fj r hr) =
    (ResidualSourceFrames.iterationFrame nativeModules a u fi l hl).hom.app (E.module ⟨X,x⟩) ≫
      (Scheme.Modules.pullback l).map (E.transition (CoGrothendieck.cartesianLift x fi)) ≫
        E.transition (ResidualRelationArrows.leftArrow x a u fi l hl) := by
  have hi := frame_transition E hCoh x _ a u fi l hl
    (ResidualRelationArrows.leftArrow x a u fi l hl).fiber (𝟙 _)
    (ResidualRelationArrows.leftArrow_atlas x a u fi l hl)
  have hj := frame_transition E hCoh x _ b u fj r hr
    (ResidualRelationArrows.rightArrow x a b α u fj r hr).fiber
    (pullHom α.hom u (u ≫ a) (u ≫ b) rfl rfl)
    (ResidualRelationArrows.rightArrow_atlas x a b α u fj r hr)
  have hi' : (ResidualSourceFrames.iterationFrame nativeModules a u fi l hl).hom.app (E.module ⟨X,x⟩) ≫
      (Scheme.Modules.pullback l).map (E.transition (CoGrothendieck.cartesianLift x fi)) ≫
        E.transition (ResidualRelationArrows.leftArrow x a u fi l hl) =
      (Scheme.Modules.pullbackComp u a).hom.app (E.module ⟨X,x⟩) ≫
        E.transition (CoGrothendieck.cartesianLift x (u ≫ a)) := hi
  have hj' : (ResidualSourceFrames.iterationFrame nativeModules b u fj r hr).hom.app (E.module ⟨X,x⟩) ≫
      (Scheme.Modules.pullback r).map (E.transition (CoGrothendieck.cartesianLift x fj)) ≫
        E.transition (ResidualRelationArrows.rightArrow x a b α u fj r hr) =
      (Scheme.Modules.pullbackComp u b).hom.app (E.module ⟨X,x⟩) ≫
        E.transition (ResidualRelationArrows.targetAtlasArrow x a b α u) := hj
  have ha : (Scheme.Modules.pullback u).map
      (((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α.hom).hom) ≫
        (Scheme.Modules.pullbackComp u b).hom.app (E.module ⟨X,x⟩) =
      (Scheme.Modules.pullbackComp u a).hom.app (E.module ⟨X,x⟩) ≫
        ((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom
          (u ≫ a) (u ≫ b) (pullHom α.hom u (u ≫ a) (u ≫ b) rfl rfl)).hom :=
    action_pullback_comparison _ a b α.hom u
  have hs : ((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom
      (u ≫ a) (u ≫ b) (pullHom α.hom u (u ≫ a) (u ≫ b) rfl rfl)).hom ≫
        E.transition (ResidualRelationArrows.targetAtlasArrow x a b α u) =
      E.transition (CoGrothendieck.cartesianLift x (u ≫ a)) :=
    StackAtlasModuleAction.ofModuleOnStackData_hom_transition E hQC hCart hCoh hF
      x (u ≫ a) (u ≫ b) (stackAtlasPullIso α u (u ≫ a) (u ≫ b) rfl rfl)
  rw [hi', hj', ← Category.assoc, ha, Category.assoc, hs]

end SHIGURE.StackQuantities.ResidualRelationAmbient
