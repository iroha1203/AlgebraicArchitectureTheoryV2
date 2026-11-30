import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasAction

/-! # Recovery of an original Cartesian module by atlas descent

The comparison is generated from the original module transitions and local
structural isomorphisms. Effective descent then recovers the original module
on every test, with its chart comparison retained.

Implementation notes: Definition 6.9 supplies the original module family and
its coherence. Normalized vertical maps compare the two original pullbacks
on each chart; full faithfulness then reconstructs the test isomorphism.
An image construction would change the source module, so the comparison is
built on the full original module before forgetting quasi-coherence.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Bicategory
open SHIGURE.StackQuantities
open StackModuleAtlasActionConstruction
universe u
/-- Forgetting quasi-coherence gives the native module pseudofunctor of the original
Cartesian datum. -/
private abbrev R : StackGeometry.SchemePF.{u} :=
  Scheme.Modules.pseudofunctor.comp Adj.forget₁
/-- Effective descent takes place in these quasi-coherent fibers before recovering the
original module data. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

namespace AtlasAmbientRecovery

/-- The canonical restriction arrows realize pullback of a structural map between two different tests. -/
private theorem mixedRestrictionArrow_square (P : StackGeometry.SchemePF.{u})
    {X₁ X₂ Y Y' : Scheme.{u}}
    (x₁ : P.obj (.mk (op X₁))) (x₂ : P.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (P.map a.op.toLoc).toFunctor.obj x₁ ⟶ (P.map b.op.toLoc).toFunctor.obj x₂)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (CoGrothendieck.ι P Y').map (pullHom α g ga gb ha hb) ≫
        restrictionArrow P x₂ b g gb hb =
      restrictionArrow P x₁ a g ga ha ≫ (CoGrothendieck.ι P Y).map α := by
  let A := (P.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
    (congrArg (fun f => f.op.toLoc) ha)).hom.toNatTrans.app x₁
  let B := Cat.Hom.toNatIso (P.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
    (congrArg (fun f => f.op.toLoc) hb))
  have h : pullHom α g ga gb ha hb ≫ B.hom.app x₂ =
      A ≫ (P.map g.op.toLoc).toFunctor.map α := by
    change (A ≫ _ ≫ B.inv.app x₂) ≫ B.hom.app x₂ = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  change (CoGrothendieck.ι P Y').map (pullHom α g ga gb ha hb) ≫
      ((CoGrothendieck.ι P Y').map (B.hom.app x₂) ≫ _) =
    ((CoGrothendieck.ι P Y').map A ≫ _) ≫ _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  rw [vertical_cartesianLift, cartesianLift_vertical]

/-- A pair of Cartesian comparison squares transports the mixed-source pullback square. -/
private theorem mixedAction_pullHom_of_squares (P : StackGeometry.SchemePF.{u})
    {X₁ X₂ Y Y' : Scheme.{u}}
    (M : P.obj (.mk (op X₁))) (N : P.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb)
    (A B : P.obj (.mk (op Y))) (A' B' : P.obj (.mk (op Y')))
    (ta : (P.map a.op.toLoc).toFunctor.obj M ≅ A)
    (tb : (P.map b.op.toLoc).toFunctor.obj N ≅ B)
    (ta' : (P.map ga.op.toLoc).toFunctor.obj M ≅ A')
    (tb' : (P.map gb.op.toLoc).toFunctor.obj N ≅ B')
    (v : A ⟶ B) (v' : A' ⟶ B')
    (ka : (⟨Y',A'⟩ : CoGrothendieck P) ⟶ ⟨Y,A⟩)
    (kb : (⟨Y',B'⟩ : CoGrothendieck P) ⟶ ⟨Y,B⟩)
    (hta : restrictionArrow P M a g ga ha ≫ (CoGrothendieck.ι P Y).map ta.hom =
      (CoGrothendieck.ι P Y').map ta'.hom ≫ ka)
    (htb : restrictionArrow P N b g gb hb ≫ (CoGrothendieck.ι P Y).map tb.hom =
      (CoGrothendieck.ι P Y').map tb'.hom ≫ kb)
    (hv : (CoGrothendieck.ι P Y').map v' ≫ kb =
      ka ≫ (CoGrothendieck.ι P Y).map v) :
    pullHom (F := P) (ta.hom ≫ v ≫ tb.inv) g ga gb ha hb =
      ta'.hom ≫ v' ≫ tb'.inv := by
  let cb := restrictionArrow P N b g gb hb
  haveI : IsIso cb.fiber := by
    dsimp only [cb, restrictionArrow]
    rw [vertical_cartesianLift]
    change IsIso ((Cat.Hom.toNatIso (P.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
      (congrArg (fun f => f.op.toLoc) hb))).hom.app N)
    infer_instance
  have h := conjugated_square
    ((CoGrothendieck.ι P Y).mapIso ta) ((CoGrothendieck.ι P Y).mapIso tb)
    ((CoGrothendieck.ι P Y').mapIso ta') ((CoGrothendieck.ι P Y').mapIso tb')
    (restrictionArrow P M a g ga ha) cb ka kb
    ((CoGrothendieck.ι P Y).map v) ((CoGrothendieck.ι P Y').map v') hta htb hv
  simp only [CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    ← CategoryTheory.Functor.map_comp] at h
  apply vertical_injective (P := P)
  apply cartesian_right_cancel _ _ cb (by rfl)
  exact (mixedRestrictionArrow_square P M N a b (ta.hom ≫ v ≫ tb.inv)
    g ga gb ha hb).trans h.symm

variable {F : StackGeometry.SchemePF.{u}} (E : ModuleOnStackData F)

/-- The original normalized fiber map between pullbacks from two stack tests. -/
def crossHom (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂) :
    (Scheme.Modules.pullback a).obj (E.module ⟨X₁,x₁⟩) ⟶
      (Scheme.Modules.pullback b).obj (E.module ⟨X₂,x₂⟩) :=
  (comparison E hCart x₁ a).hom ≫
    fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x₁)
      (t := (F.map b.op.toLoc).toFunctor.obj x₂) α ≫ (comparison E hCart x₂ b).inv

/-- Cartesian original transitions make the mixed-test comparison invertible. -/
def crossIso (hCart : E.IsCartesian)
    {X₁ X₂ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂) :
    (Scheme.Modules.pullback a).obj (E.module ⟨X₁,x₁⟩) ≅
      (Scheme.Modules.pullback b).obj (E.module ⟨X₂,x₂⟩) :=
  comparison E hCart x₁ a ≪≫
    fiberIso E hCart (s := (F.map a.op.toLoc).toFunctor.obj x₁)
      (t := (F.map b.op.toLoc).toFunctor.obj x₂) α ≪≫ (comparison E hCart x₂ b).symm

/-- The mixed-test comparison reads the original normalized fiber map. -/
theorem crossIso_hom (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂) :
    (crossIso E hCart x₁ x₂ a b α).hom = crossHom E hCart hCoh x₁ x₂ a b α := by
  simp only [crossIso, crossHom, Iso.trans_hom, Iso.symm_hom]
  rfl

/-- Composition of the mixed-test comparisons follows from original module coherence. -/
theorem crossHom_comp (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ X₃ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (x₃ : F.obj (.mk (op X₃))) (a : Y ⟶ X₁) (b : Y ⟶ X₂) (c : Y ⟶ X₃)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂)
    (β : (F.map b.op.toLoc).toFunctor.obj x₂ ⟶ (F.map c.op.toLoc).toFunctor.obj x₃) :
    crossHom E hCart hCoh x₁ x₂ a b α ≫ crossHom E hCart hCoh x₂ x₃ b c β =
      crossHom E hCart hCoh x₁ x₃ a c (α ≫ β) := by
  dsimp only [crossHom]
  rw [fiberMap_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The mixed-test comparison commutes with ordinary scheme pullback. -/
private theorem crossHom_pullHom (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y Y' : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    pullHom (F := R) (crossHom E hCart hCoh x₁ x₂ a b α) g ga gb ha hb =
      crossHom E hCart hCoh x₁ x₂ ga gb (pullHom α g ga gb ha hb) := by
  let K := totalModuleFunctor E hCart hCoh
  have hs := congrArg K.map (mixedRestrictionArrow_square F x₁ x₂ a b α g ga gb ha hb)
  simp only [CategoryTheory.Functor.map_comp] at hs
  rw [← fiberMap_total E hCart hCoh (pullHom α g ga gb ha hb),
    ← fiberMap_total E hCart hCoh α] at hs
  exact mixedAction_pullHom_of_squares R (E.module ⟨X₁,x₁⟩) (E.module ⟨X₂,x₂⟩)
    a b g ga gb ha hb
    (E.module (CoGrothendieck.domainCartesianLift x₁ a))
    (E.module (CoGrothendieck.domainCartesianLift x₂ b))
    (E.module (CoGrothendieck.domainCartesianLift x₁ ga))
    (E.module (CoGrothendieck.domainCartesianLift x₂ gb))
    (comparison E hCart x₁ a) (comparison E hCart x₂ b)
    (comparison E hCart x₁ ga) (comparison E hCart x₂ gb)
    (fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x₁)
      (t := (F.map b.op.toLoc).toFunctor.obj x₂) α)
    (fiberMap E hCart hCoh (s := (F.map ga.op.toLoc).toFunctor.obj x₁)
      (t := (F.map gb.op.toLoc).toFunctor.obj x₂) (pullHom α g ga gb ha hb))
    (K.map (restrictionArrow F x₁ a g ga ha)) (K.map (restrictionArrow F x₂ b g gb hb))
    (comparison_restriction E hCart hCoh x₁ a g ga ha)
    (comparison_restriction E hCart hCoh x₂ b g gb hb) hs

/-- The categorical cancellation used to compare atlas descent with the original module. -/
private theorem descent_comm_of_readings {C : Type*} [Category C]
    {A B A' B' D D' N : C}
    (ci : A ≅ B) (cj : A' ≅ B') (di : N ≅ D) (dj : N ≅ D')
    (s : B ⟶ D) (t : B' ⟶ D') (p : A ⟶ N) (r : A' ⟶ N) (w : A ⟶ A')
    (hs : s = ci.inv ≫ p ≫ di.hom) (ht : t = cj.inv ≫ r ≫ dj.hom)
    (hw : w ≫ r = p) :
    s ≫ (di.inv ≫ dj.hom) = (ci.inv ≫ w ≫ cj.hom) ≫ t := by
  rw [hs, ht]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hw]
  simp only [Category.assoc]

/-- A specified pullHom equality gives the mapped morphism in its composition frames. -/
private theorem mapped_of_pullHom (P : StackGeometry.SchemePF.{u})
    {X₁ X₂ Y Y' : Scheme.{u}}
    (M : P.obj (.mk (op X₁))) (N : P.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (m : (P.map a.op.toLoc).toFunctor.obj M ⟶ (P.map b.op.toLoc).toFunctor.obj N)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb)
    (n : (P.map ga.op.toLoc).toFunctor.obj M ⟶ (P.map gb.op.toLoc).toFunctor.obj N)
    (hn : pullHom m g ga gb ha hb = n) :
    (P.map g.op.toLoc).toFunctor.map m =
      (P.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
        (congrArg (fun f => f.op.toLoc) ha)).inv.toNatTrans.app M ≫ n ≫
      (P.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
        (congrArg (fun f => f.op.toLoc) hb)).hom.toNatTrans.app N := by
  rw [map_eq_pullHom (F := P) m g ga gb ha hb, hn]

/-- The original mixed-test comparison on a refinement retains both composition constraints. -/
theorem crossIso_pullback_reading (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y Y' : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (Scheme.Modules.pullback g).map (crossIso E hCart x₁ x₂ a b α).hom =
      (R.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
        (congrArg (fun f => f.op.toLoc) ha)).inv.toNatTrans.app (E.module ⟨X₁,x₁⟩) ≫
      crossHom E hCart hCoh x₁ x₂ ga gb (pullHom α g ga gb ha hb) ≫
      (R.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
        (congrArg (fun f => f.op.toLoc) hb)).hom.toNatTrans.app (E.module ⟨X₂,x₂⟩) := by
  have h := mapped_of_pullHom R (E.module ⟨X₁,x₁⟩) (E.module ⟨X₂,x₂⟩) a b
    (crossHom E hCart hCoh x₁ x₂ a b α) g ga gb ha hb
    (crossHom E hCart hCoh x₁ x₂ ga gb (pullHom α g ga gb ha hb))
    (crossHom_pullHom E hCart hCoh x₁ x₂ a b α g ga gb ha hb)
  exact (congrArg (R.map g.op.toLoc).toFunctor.map (crossIso_hom E hCart hCoh x₁ x₂ a b α)).trans h

/-- The mixed-test comparison has the original inverse-vertical transition formula. -/
private theorem crossIso_hom_inverse (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ≅ (F.map b.op.toLoc).toFunctor.obj x₂) :
    letI := hCart (CoGrothendieck.cartesianLift x₂ b)
    (crossIso E hCart x₁ x₂ a b α.hom).hom =
      E.transition (CoGrothendieck.cartesianLift x₁ a) ≫
        (Scheme.Modules.pullbackId Y).inv.app
          (E.module (CoGrothendieck.domainCartesianLift x₁ a)) ≫
        E.transition ((CoGrothendieck.ι F Y).map α.inv) ≫
        inv (E.transition (CoGrothendieck.cartesianLift x₂ b)) := by
  letI := hCart (CoGrothendieck.cartesianLift x₂ b)
  rw [crossIso_hom E hCart hCoh]
  dsimp only [crossHom]
  rw [fiberMap_inverse]
  have hi : inv α.hom = α.inv := IsIso.inv_eq_of_hom_inv_id α.hom_inv_id
  simp only [fiberIso, comparison, Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc]
  rw [hi]
  rfl

/-- The original structural cocycle supplies the module descent comparison square. -/
private theorem nativeDatumComm (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) {Y : Scheme.{u}} (q : Y ⟶ T.base)
    {i j : L.cover.I₀} (a : Y ⟶ L.cover.X i) (b : Y ⟶ L.cover.X j)
    (ha : a ≫ L.cover.f i = q) (hb : b ≫ L.cover.f j = q) :
    (Scheme.Modules.pullback a).map
        (crossIso E hCart x T.fiber (L.leg i) (L.cover.f i) (L.comparison i).hom).hom ≫
      ((R.mapComp' (L.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun f => f.op.toLoc) ha)).inv.toNatTrans.app (E.module T) ≫
       (R.mapComp' (L.cover.f j).op.toLoc b.op.toLoc q.op.toLoc
        (congrArg (fun f => f.op.toLoc) hb)).hom.toNatTrans.app (E.module T)) =
    ((R.mapComp' (L.leg i).op.toLoc a.op.toLoc (a ≫ L.leg i).op.toLoc).inv.toNatTrans.app
        (E.module ⟨X,x⟩) ≫
      crossHom E hCart hCoh x x (a ≫ L.leg i) (b ≫ L.leg j)
        (L.structuralHom q a b ha hb) ≫
      (R.mapComp' (L.leg j).op.toLoc b.op.toLoc (b ≫ L.leg j).op.toLoc).hom.toNatTrans.app
        (E.module ⟨X,x⟩)) ≫
      (Scheme.Modules.pullback b).map
        (crossIso E hCart x T.fiber (L.leg j) (L.cover.f j) (L.comparison j).hom).hom := by
  let ci := (Cat.Hom.toNatIso (R.mapComp' (L.leg i).op.toLoc a.op.toLoc
    (a ≫ L.leg i).op.toLoc)).app (E.module ⟨X,x⟩)
  let cj := (Cat.Hom.toNatIso (R.mapComp' (L.leg j).op.toLoc b.op.toLoc
    (b ≫ L.leg j).op.toLoc)).app (E.module ⟨X,x⟩)
  let di := (Cat.Hom.toNatIso (R.mapComp' (L.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun f => f.op.toLoc) ha))).app (E.module T)
  let dj := (Cat.Hom.toNatIso (R.mapComp' (L.cover.f j).op.toLoc b.op.toLoc q.op.toLoc
    (congrArg (fun f => f.op.toLoc) hb))).app (E.module T)
  let ei := stackAtlasPullIso (L.comparison i) a (a ≫ L.leg i) q rfl ha
  let ej := stackAtlasPullIso (L.comparison j) b (b ≫ L.leg j) q rfl hb
  have hs := crossIso_pullback_reading E hCart hCoh x T.fiber
    (L.leg i) (L.cover.f i) (L.comparison i).hom a (a ≫ L.leg i) q rfl ha
  have ht := crossIso_pullback_reading E hCart hCoh x T.fiber
    (L.leg j) (L.cover.f j) (L.comparison j).hom b (b ≫ L.leg j) q rfl hb
  have hw : crossHom E hCart hCoh x x (a ≫ L.leg i) (b ≫ L.leg j)
        (L.structuralHom q a b ha hb) ≫
      crossHom E hCart hCoh x T.fiber (b ≫ L.leg j) q ej.hom =
    crossHom E hCart hCoh x T.fiber (a ≫ L.leg i) q ei.hom := by
    rw [crossHom_comp]
    congr 1
    change (ei.hom ≫ ej.inv) ≫ ej.hom = ei.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact descent_comm_of_readings ci cj di dj
    ((Scheme.Modules.pullback a).map
      (crossIso E hCart x T.fiber (L.leg i) (L.cover.f i) (L.comparison i).hom).hom)
    ((Scheme.Modules.pullback b).map
      (crossIso E hCart x T.fiber (L.leg j) (L.cover.f j) (L.comparison j).hom).hom)
    (crossHom E hCart hCoh x T.fiber (a ≫ L.leg i) q ei.hom)
    (crossHom E hCart hCoh x T.fiber (b ≫ L.leg j) q ej.hom)
    (crossHom E hCart hCoh x x (a ≫ L.leg i) (b ≫ L.leg j)
      (L.structuralHom q a b ha hb)) hs ht hw

/-- The chart comparison retains the two original pulled-back quasi-coherent modules. -/
private def localComparisonIso (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian)
    (hCoh : E.IsCoherent) (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) (i : L.cover.I₀) :
    (L.moduleDescentData (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)).obj i ≅
      ((fppfModuleComparison L.cover).obj ⟨E.module T,hQC T⟩).obj i :=
  ObjectProperty.isoMk _
    (crossIso E hCart x T.fiber (L.leg i) (L.cover.f i) (L.comparison i).hom)

/-- Compatibility of chart isomorphisms over all common refinements. -/
private def ChartCompatibility {P : StackGeometry.SchemePF.{u}} {ι : Type*}
    {S : Scheme.{u}} {V : ι → Scheme.{u}} {f : ∀ i, V i ⟶ S}
    {D₁ D₂ : P.DescentData f} (e : ∀ i, D₁.obj i ≅ D₂.obj i) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (a : Y ⟶ V i) (b : Y ⟶ V j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q),
    (P.map a.op.toLoc).toFunctor.map (e i).hom ≫ D₂.hom q a b ha hb =
      D₁.hom q a b ha hb ≫ (P.map b.op.toLoc).toFunctor.map (e j).hom

/-- Assemble compatible chart isomorphisms into a descent isomorphism. -/
private def descentIsoOfCharts {P : StackGeometry.SchemePF.{u}} {ι : Type*}
    {S : Scheme.{u}} {V : ι → Scheme.{u}} {f : ∀ i, V i ⟶ S}
    {D₁ D₂ : P.DescentData f} (e : ∀ i, D₁.obj i ≅ D₂.obj i)
    (comm : ChartCompatibility (D₁ := D₁) (D₂ := D₂) e) : D₁ ≅ D₂ :=
  DescentData.isoMk e comm

/-- Substitute the original action map into the framed native comparison square. -/
private theorem square_of_middle_eq {C : Type*} [Category C] {A B D U V Z : C}
    {s : A ⟶ B} {d : B ⟶ Z} {p : A ⟶ U} {m n : U ⟶ V} {q : V ⟶ D} {t : D ⟶ Z}
    (hm : m = n) (square : s ≫ d = (p ≫ n ≫ q) ≫ t) :
    s ≫ d = (p ≫ m ≫ q) ≫ t := hm.symm ▸ square

/-- Forgetting the QC fiber preserves each leg of the composition frame. -/
private theorem qcFrame_hom {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : quasiCoherentModulesPseudofunctor.obj X) :
    ((quasiCoherentModulesPseudofunctor.mapComp' f g fg h).hom.toNatTrans.app M).hom =
      (R.mapComp' f g fg h).hom.toNatTrans.app M.obj := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  rfl

private theorem qcFrame_inv {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : quasiCoherentModulesPseudofunctor.obj X) :
    ((quasiCoherentModulesPseudofunctor.mapComp' f g fg h).inv.toNatTrans.app M).hom =
      (R.mapComp' f g fg h).inv.toNatTrans.app M.obj := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  rfl

/-- The chart arrows of a canonical descent datum are the two composition frames. -/
private theorem canonicalDatum_hom {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S Y : C} {ι : Type*}
    {V : ι → C} (f : ∀ i, V i ⟶ S) (M : P.obj (.mk (op S)))
    (q : Y ⟶ S) {i j : ι} (a : Y ⟶ V i) (b : Y ⟶ V j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((P.toDescentData f).obj M).hom q a b ha hb =
      (P.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).inv.toNatTrans.app M ≫
      (P.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) hb)).hom.toNatTrans.app M := by
  change (DescentData.ofObj (F := P) (f := f) M).hom q a b ha hb = _
  rw [DescentData.ofObj_hom]

/-- The canonical datum reads as the two native composition frames. -/
private theorem target_native_reading
    {T Y : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (M : quasiCoherentModulesPseudofunctor.obj (.mk (op T))) (q : Y ⟶ T) {i j : ι}
    (a : Y ⟶ U i) (b : Y ⟶ U j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (((quasiCoherentModulesPseudofunctor.toDescentData f).obj M).hom q a b ha hb).hom =
      (R.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun f => f.op.toLoc) ha)).inv.toNatTrans.app M.obj ≫
      (R.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc
        (congrArg (fun f => f.op.toLoc) hb)).hom.toNatTrans.app M.obj := by
  subst q
  let q := a ≫ f i
  have ha : a ≫ f i = q := rfl
  have read := congrArg (fun m => m.hom)
    (canonicalDatum_hom quasiCoherentModulesPseudofunctor f M q a b ha hb)
  exact read.trans (congrArg₂ (· ≫ ·)
    (qcFrame_inv _ _ _ (congrArg (fun k => k.op.toLoc) ha) M)
    (qcFrame_hom _ _ _ (congrArg (fun k => k.op.toLoc) hb) M))

private theorem qcComp_hom {Y : Scheme.{u}} {A B C : quasiCoherentModulesPseudofunctor.obj (.mk (op Y))}
    (a : A ⟶ B) (b : B ⟶ C) : (a ≫ b).hom = a.hom ≫ b.hom := rfl

/-- The chart comparisons respect the actual atlas-module descent datum. -/
private theorem localComparisonIso_comm (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian)
    (hCoh : E.IsCoherent) (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) :
    ChartCompatibility
      (D₁ := L.moduleDescentData (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x))
      (D₂ := (fppfModuleComparison L.cover).obj ⟨E.module T,hQC T⟩)
      (localComparisonIso E hQC hCart hCoh hF x L) := by
  intro Y q i j a b ha hb
  subst q
  apply ObjectProperty.hom_ext
  rw [qcComp_hom, qcComp_hom, target_native_reading L.cover.f ⟨E.module T,hQC T⟩
    (a ≫ L.cover.f i) a b rfl hb]
  exact square_of_middle_eq
    (StackAtlasModuleAction.ofModuleOnStackData_hom_forward E hQC hCart hCoh hF x
      (a ≫ L.leg i) (b ≫ L.leg j) (L.structuralHom (a ≫ L.cover.f i) a b rfl hb))
    (nativeDatumComm E hCart hCoh x L (a ≫ L.cover.f i) a b rfl hb)

end AtlasAmbientRecovery
end SHIGURE.SchemeDescent

namespace SHIGURE.StackQuantities.ModuleOnStackData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SHIGURE.SchemeDescent SHIGURE.SchemeDescent.AtlasAmbientRecovery
universe u
/-- Quasi-coherent pullback fibers allow the descended atlas data to be compared with the
original native module. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}
variable {F : StackGeometry.SchemePF.{u}}

/-- The action of an original Cartesian module descends to its original
module on a test, using the given local structural comparisons. -/
def atlasDescentIso (E : SHIGURE.StackQuantities.ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) :
    L.moduleDescentData (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) ≅
      (fppfModuleComparison L.cover).obj ⟨E.module T,hQC T⟩ :=
  descentIsoOfCharts (localComparisonIso E hQC hCart hCoh hF x L)
    (localComparisonIso_comm E hQC hCart hCoh hF x L)

/-- Each chart reads the original atlas and test transitions, with the
inverse of its original structural comparison and the native pullback unit. -/
theorem atlasDescentIso_hom (E : SHIGURE.StackQuantities.ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) (i : L.cover.I₀) :
    letI := hCart (CoGrothendieck.cartesianLift T.fiber (L.cover.f i))
    (((E.atlasDescentIso hQC hCart hCoh hF x L).hom).hom i).hom =
      E.transition (CoGrothendieck.cartesianLift x (L.leg i)) ≫
        (Scheme.Modules.pullbackId (L.cover.X i)).inv.app
          (E.module (CoGrothendieck.domainCartesianLift x (L.leg i))) ≫
        E.transition ((CoGrothendieck.ι F (L.cover.X i)).map (L.comparison i).inv) ≫
        inv (E.transition (CoGrothendieck.cartesianLift T.fiber (L.cover.f i))) :=
  crossIso_hom_inverse E hCart hCoh x T.fiber (L.leg i) (L.cover.f i) (L.comparison i)

/-- Full faithfulness of actual fppf module descent recovers the original
quasi-coherent module on the complete test scheme. -/
def atlasQuasiCoherentModuleIso (E : SHIGURE.StackQuantities.ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) :
    L.descendedModule (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) ≅
      ⟨E.module T,hQC T⟩ :=
  (fppfModuleComparison_fullyFaithful L.cover).preimageIso
    (L.descendedModuleComparison
        (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) ≪≫
      E.atlasDescentIso hQC hCart hCoh hF x L)

/-- The recovery on each original covering member is the descent counit
followed by the comparison generated from the original transitions. -/
theorem atlasQuasiCoherentModuleIso_local (E : SHIGURE.StackQuantities.ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) (i : L.cover.I₀) :
    (Q.map (L.cover.f i).op.toLoc).toFunctor.map
        (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x L).hom =
      (L.descendedModuleComparison
          (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)).hom.hom i ≫
        (E.atlasDescentIso hQC hCart hCoh hF x L).hom.hom i := by
  exact congrArg (fun m => m.hom i)
    ((fppfModuleComparison_fullyFaithful L.cover).map_preimage
      (L.descendedModuleComparison
          (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) ≪≫
        E.atlasDescentIso hQC hCart hCoh hF x L).hom)

/-- The underlying ordinary module isomorphism of the recovered test. -/
def atlasModuleIso (E : SHIGURE.StackQuantities.ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (L : StackAtlasLocalLifts F x T) :
    (L.descendedModule (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)).obj ≅
      E.module T :=
  (quasiCoherentModulesProperty.prop (.mk (op T.base))).ι.mapIso
    (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x L)

end SHIGURE.StackQuantities.ModuleOnStackData
