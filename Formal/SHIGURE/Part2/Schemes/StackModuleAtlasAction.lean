import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleDescent
import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # The atlas action of an original Cartesian module on a stack

The action is constructed from the original module transitions. Its functor
laws and compatibility with ordinary scheme pullback follow from the original
identity and composition equations.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Bicategory
open SHIGURE.StackQuantities
universe u

/-- The scheme-module pseudofunctor retains module pullbacks after forgetting their adjunction data. -/
private abbrev R : StackGeometry.SchemePF.{u} :=
  Scheme.Modules.pseudofunctor.comp Adj.forget₁

/-- Equality of vertical arrows in the Grothendieck construction reflects equality of the original fiber morphisms. -/
theorem vertical_injective {P : StackGeometry.SchemePF.{u}}
    {Y : Scheme.{u}} {s t : P.obj (.mk (op Y))} {α β : s ⟶ t}
    (h : (CoGrothendieck.ι P Y).map α = (CoGrothendieck.ι P Y).map β) : α = β := by
  obtain ⟨hb, hf⟩ := (CoGrothendieck.Hom.ext_iff _ _).mp h
  simpa only [CoGrothendieck.ι_map_fiber, eqToHom_refl,
    Category.comp_id, cancel_mono] using hf

/-- The composition comparison followed by a Cartesian lift maps the pullback along the composite leg to the pullback along the original leg. -/
def restrictionArrow (P : StackGeometry.SchemePF.{u})
    {X Y Y' : Scheme.{u}} (x : P.obj (.mk (op X))) (a : Y ⟶ X)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X) (ha : g ≫ a = ga) :
    (⟨Y', (P.map ga.op.toLoc).toFunctor.obj x⟩ : CoGrothendieck P) ⟶
      ⟨Y, (P.map a.op.toLoc).toFunctor.obj x⟩ :=
  (CoGrothendieck.ι P Y').map
    ((P.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
      (congrArg (fun f => f.op.toLoc) ha)).hom.toNatTrans.app x) ≫
    CoGrothendieck.cartesianLift ((P.map a.op.toLoc).toFunctor.obj x) g

/-- Following the restriction arrow by the original Cartesian lift gives the Cartesian lift along the composite leg. -/
theorem restrictionArrow_lift (P : StackGeometry.SchemePF.{u})
    {X Y Y' : Scheme.{u}} (x : P.obj (.mk (op X))) (a : Y ⟶ X)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X) (ha : g ≫ a = ga) :
    restrictionArrow P x a g ga ha ≫ CoGrothendieck.cartesianLift x a =
      CoGrothendieck.cartesianLift x ga := by
  subst ga
  dsimp only [restrictionArrow]
  rw [Category.assoc, cartesianLift_comp]
  rw [← vertical_cartesianLift P (g ≫ a) x
    ((P.mapComp a.op.toLoc g.op.toLoc).inv.toNatTrans.app x)]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  simp only [Pseudofunctor.mapComp', Iso.trans_hom,
    ← Cat.Hom₂.comp_app]
  simp
  exact Category.id_comp _

/-- A pulled fiber morphism followed by the target restriction arrow equals the source restriction arrow followed by the original morphism. -/
theorem restrictionArrow_square (P : StackGeometry.SchemePF.{u})
    {X Y Y' : Scheme.{u}} (x : P.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (P.map a.op.toLoc).toFunctor.obj x ⟶ (P.map b.op.toLoc).toFunctor.obj x)
    (g : Y' ⟶ Y) (ga gb : Y' ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (CoGrothendieck.ι P Y').map (pullHom α g ga gb ha hb) ≫
        restrictionArrow P x b g gb hb =
      restrictionArrow P x a g ga ha ≫ (CoGrothendieck.ι P Y).map α := by
  let A := (P.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
    (congrArg (fun f => f.op.toLoc) ha)).hom.toNatTrans.app x
  let B := Cat.Hom.toNatIso (P.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
    (congrArg (fun f => f.op.toLoc) hb))
  have h : pullHom α g ga gb ha hb ≫ B.hom.app x =
      A ≫ (P.map g.op.toLoc).toFunctor.map α := by
    change (A ≫ _ ≫ B.inv.app x) ≫ B.hom.app x = _
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  change (CoGrothendieck.ι P Y').map (pullHom α g ga gb ha hb) ≫
      ((CoGrothendieck.ι P Y').map (B.hom.app x) ≫ _) =
    ((CoGrothendieck.ι P Y').map A ≫ _) ≫ _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  rw [vertical_cartesianLift, cartesianLift_vertical]

/-- Postcomposition by an arrow with invertible fiber component can be cancelled between arrows with the same base map. -/
theorem cartesian_right_cancel {P : StackGeometry.SchemePF.{u}}
    {A B C : CoGrothendieck P} (f g : A ⟶ B) (k : B ⟶ C)
    [IsIso k.fiber] (hb : f.base = g.base) (h : f ≫ k = g ≫ k) : f = g := by
  obtain ⟨fb, ff⟩ := f
  obtain ⟨gb, gf⟩ := g
  dsimp only at hb
  subst gb
  obtain ⟨_, hf⟩ := (CoGrothendieck.Hom.ext_iff _ _).mp h
  have e : ff ≫ (P.map fb.op.toLoc).toFunctor.map k.fiber ≫
      (P.mapComp k.base.op.toLoc fb.op.toLoc).inv.toNatTrans.app C.fiber =
    gf ≫ (P.map fb.op.toLoc).toFunctor.map k.fiber ≫
      (P.mapComp k.base.op.toLoc fb.op.toLoc).inv.toNatTrans.app C.fiber := by
    simpa only [CoGrothendieck.categoryStruct_comp_fiber, eqToHom_refl, Category.comp_id] using hf
  simp only [← Category.assoc] at e
  have hff : ff = gf := (cancel_mono _).1 ((cancel_mono _).1 e)
  cases hff
  rfl

/-- Compatible comparison isomorphisms transport a commuting square to the square between the conjugated horizontal maps. -/
theorem conjugated_square {C : Type*} [Category C]
    {A B A' B' D E D' E' : C}
    (a : A ≅ D) (b : B ≅ E) (a' : A' ≅ D') (b' : B' ≅ E')
    (ca : A' ⟶ A) (cb : B' ⟶ B) (ka : D' ⟶ D) (kb : E' ⟶ E)
    (v : D ⟶ E) (v' : D' ⟶ E')
    (ha : ca ≫ a.hom = a'.hom ≫ ka)
    (hb : cb ≫ b.hom = b'.hom ≫ kb) (hv : v' ≫ kb = ka ≫ v) :
    (a'.hom ≫ v' ≫ b'.inv) ≫ cb = ca ≫ (a.hom ≫ v ≫ b.inv) := by
  apply (cancel_mono b.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hb, Iso.inv_hom_id_assoc, hv]
  rw [← Category.assoc a'.hom ka v, ← ha]
  simp only [Category.assoc]

/-- Compatible restriction squares identify the pullback of a conjugated fiber map with the conjugated restricted map. -/
private theorem action_pullHom_of_squares (P : StackGeometry.SchemePF.{u})
    {X Y Y' : Scheme.{u}} (M : P.obj (.mk (op X))) (a b : Y ⟶ X)
    (g : Y' ⟶ Y) (ga gb : Y' ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb)
    (A B : P.obj (.mk (op Y))) (A' B' : P.obj (.mk (op Y')))
    (ta : (P.map a.op.toLoc).toFunctor.obj M ≅ A)
    (tb : (P.map b.op.toLoc).toFunctor.obj M ≅ B)
    (ta' : (P.map ga.op.toLoc).toFunctor.obj M ≅ A')
    (tb' : (P.map gb.op.toLoc).toFunctor.obj M ≅ B')
    (v : A ⟶ B) (v' : A' ⟶ B')
    (ka : (⟨Y',A'⟩ : CoGrothendieck P) ⟶ ⟨Y,A⟩)
    (kb : (⟨Y',B'⟩ : CoGrothendieck P) ⟶ ⟨Y,B⟩)
    (hta : restrictionArrow P M a g ga ha ≫ (CoGrothendieck.ι P Y).map ta.hom =
      (CoGrothendieck.ι P Y').map ta'.hom ≫ ka)
    (htb : restrictionArrow P M b g gb hb ≫ (CoGrothendieck.ι P Y).map tb.hom =
      (CoGrothendieck.ι P Y').map tb'.hom ≫ kb)
    (hv : (CoGrothendieck.ι P Y').map v' ≫ kb =
      ka ≫ (CoGrothendieck.ι P Y).map v) :
    pullHom (F := P) (ta.hom ≫ v ≫ tb.inv) g ga gb ha hb =
      ta'.hom ≫ v' ≫ tb'.inv := by
  let cb := restrictionArrow P M b g gb hb
  haveI : IsIso cb.fiber := by
    dsimp only [cb, restrictionArrow]
    rw [vertical_cartesianLift]
    change IsIso ((Cat.Hom.toNatIso (P.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
      (congrArg (fun f => f.op.toLoc) hb))).hom.app M)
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
  exact (restrictionArrow_square P M a b (ta.hom ≫ v ≫ tb.inv)
    g ga gb ha hb).trans h.symm

namespace StackModuleAtlasActionConstruction
variable {F : StackGeometry.SchemePF.{u}} (E : ModuleOnStackData F)

/-- The original Cartesian transitions give a functor between the actual
Grothendieck constructions of stack tests and scheme modules. -/
def totalModuleFunctor (hCart : E.IsCartesian) (hCoh : E.IsCoherent) :
    CoGrothendieck F ⥤ CoGrothendieck R where
  obj T := ⟨T.base, E.module T⟩
  map {S T} f := by
    letI := hCart f
    exact ⟨f.base, inv (E.transition f)⟩
  map_id T := by
    letI := hCart (𝟙 T)
    refine CoGrothendieck.Hom.ext (F := R) _ _ ?_ ?_
    · rfl
    simp only [eqToHom_refl, Category.comp_id]
    change inv (E.transition (𝟙 T)) = (Scheme.Modules.pullbackId T.base).inv.app (E.module T)
    apply (cancel_epi (E.transition (𝟙 T))).1
    rw [IsIso.hom_inv_id, hCoh.1 T, Iso.hom_inv_id_app]
    rfl
  map_comp {S T U} f g := by
    letI := hCart f
    letI := hCart g
    letI := hCart (f ≫ g)
    refine CoGrothendieck.Hom.ext (F := R) _ _ ?_ ?_
    · rfl
    simp only [eqToHom_refl, Category.comp_id]
    change inv (E.transition (f ≫ g)) = inv (E.transition f) ≫
      (Scheme.Modules.pullback f.base).map (inv (E.transition g)) ≫
        (Scheme.Modules.pullbackComp f.base g.base).hom.app (E.module U)
    apply (cancel_epi (E.transition (f ≫ g))).1
    rw [IsIso.hom_inv_id]
    rw [hCoh.2 f g]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc,
      ← CategoryTheory.Functor.map_comp_assoc, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
    rfl

/-- The total module functor sends a vertical structural arrow to a module map, normalized by the identity-pullback comparison. -/
def fiberMap (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {Y : Scheme.{u}} {s t : F.obj (.mk (op Y))} (α : s ⟶ t) :
    E.module ⟨Y,s⟩ ⟶ E.module ⟨Y,t⟩ :=
  ((totalModuleFunctor E hCart hCoh).map ((CoGrothendieck.ι F Y).map α)).fiber ≫
    (Scheme.Modules.pullbackId Y).hom.app (E.module ⟨Y,t⟩)

/-- Embedding the normalized fiber map vertically recovers the image of the structural arrow under the total module functor. -/
theorem fiberMap_total (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {Y : Scheme.{u}} {s t : F.obj (.mk (op Y))} (α : s ⟶ t) :
    (CoGrothendieck.ι R Y).map (fiberMap E hCart hCoh α) =
      (totalModuleFunctor E hCart hCoh).map ((CoGrothendieck.ι F Y).map α) := by
  refine CoGrothendieck.Hom.ext (F := R) _ _ ?_ ?_
  · rfl
  simp only [eqToHom_refl, Category.comp_id, CoGrothendieck.ι_map_fiber]
  change (_ ≫ (Scheme.Modules.pullbackId Y).hom.app _) ≫
    (Scheme.Modules.pullbackId Y).inv.app _ = _
  rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- The normalized module map assigned to an identity structural arrow is the identity. -/
theorem fiberMap_id (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {Y : Scheme.{u}} (s : F.obj (.mk (op Y))) :
    fiberMap E hCart hCoh (𝟙 s) = 𝟙 _ := by
  apply vertical_injective (P := R)
  rw [fiberMap_total E, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- The normalized module map of a composite structural arrow is the composite of the normalized maps. -/
theorem fiberMap_comp (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {Y : Scheme.{u}} {s t r : F.obj (.mk (op Y))} (α : s ⟶ t) (β : t ⟶ r) :
    fiberMap E hCart hCoh (α ≫ β) =
      fiberMap E hCart hCoh (s := s) (t := t) α ≫
        fiberMap E hCart hCoh (s := t) (t := r) β := by
  apply vertical_injective (P := R)
  rw [CategoryTheory.Functor.map_comp, fiberMap_total E, fiberMap_total E,
    fiberMap_total E, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- The Cartesian transition identifies the pullback of the module at a stack test with the module at its restricted test. -/
def comparison (hCart : E.IsCartesian) {X Y : Scheme.{u}}
    (x : F.obj (.mk (op X))) (a : Y ⟶ X) :
    (Scheme.Modules.pullback a).obj (E.module ⟨X,x⟩) ≅
      E.module (CoGrothendieck.domainCartesianLift x a) := by
  letI := hCart (CoGrothendieck.cartesianLift x a)
  exact asIso (E.transition (CoGrothendieck.cartesianLift x a))

/-- The vertical comparison followed by the image of the stack Cartesian lift equals the native module Cartesian lift. -/
theorem comparison_lift (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a : Y ⟶ X) :
    (CoGrothendieck.ι R Y).map (comparison E hCart x a).hom ≫
        (totalModuleFunctor E hCart hCoh).map (CoGrothendieck.cartesianLift x a) =
      CoGrothendieck.cartesianLift (F := R) (E.module ⟨X,x⟩) a := by
  letI := hCart (CoGrothendieck.cartesianLift x a)
  change (CoGrothendieck.ι R Y).map (comparison E hCart x a).hom ≫
      (⟨a, (comparison E hCart x a).inv⟩ :
        (⟨Y, E.module (CoGrothendieck.domainCartesianLift x a)⟩ : CoGrothendieck R) ⟶
          ⟨X, E.module ⟨X,x⟩⟩) = _
  rw [← vertical_cartesianLift R a (E.module ⟨X,x⟩) (comparison E hCart x a).inv]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The Cartesian module comparisons intertwine native module restriction with the total functor image of stack restriction. -/
theorem comparison_restriction (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y Y' : Scheme.{u}} (x : F.obj (.mk (op X))) (a : Y ⟶ X)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X) (ha : g ≫ a = ga) :
    restrictionArrow R (E.module ⟨X,x⟩) a g ga ha ≫
        (CoGrothendieck.ι R Y).map (comparison E hCart x a).hom =
      (CoGrothendieck.ι R Y').map (comparison E hCart x ga).hom ≫
        (totalModuleFunctor E hCart hCoh).map (restrictionArrow F x a g ga ha) := by
  let K := totalModuleFunctor E hCart hCoh
  letI : IsIso (K.map (CoGrothendieck.cartesianLift x a)).fiber := by
    letI := hCart (CoGrothendieck.cartesianLift x a)
    change IsIso (inv (E.transition (CoGrothendieck.cartesianLift x a)))
    infer_instance
  apply cartesian_right_cancel _ _ (K.map (CoGrothendieck.cartesianLift x a))
  · simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.ι_map_base,
      restrictionArrow, totalModuleFunctor, Category.id_comp, Category.comp_id]
  · calc
      _ = restrictionArrow R (E.module ⟨X,x⟩) a g ga ha ≫
          CoGrothendieck.cartesianLift (F := R) (E.module ⟨X,x⟩) a := by
        rw [Category.assoc, comparison_lift]
      _ = CoGrothendieck.cartesianLift (F := R) (E.module ⟨X,x⟩) ga :=
        restrictionArrow_lift R (E.module ⟨X,x⟩) a g ga ha
      _ = (CoGrothendieck.ι R Y').map (comparison E hCart x ga).hom ≫
          K.map (CoGrothendieck.cartesianLift x ga) :=
        (comparison_lift E hCart hCoh x ga).symm
      _ = _ := by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp, restrictionArrow_lift]

/-- The source Cartesian comparison, normalized fiber map, and inverse target comparison give a map between atlas-module pullbacks. -/
private def rawAction (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    (Scheme.Modules.pullback a).obj (E.module ⟨X,x⟩) ⟶
      (Scheme.Modules.pullback b).obj (E.module ⟨X,x⟩) :=
  (comparison E hCart x a).hom ≫
    fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x)
      (t := (F.map b.op.toLoc).toFunctor.obj x) α ≫ (comparison E hCart x b).inv

/-- Conjugating the normalized identity fiber map by the same Cartesian comparison gives the identity action map. -/
private theorem rawAction_id (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a : Y ⟶ X) :
    rawAction E hCart hCoh x a a (𝟙 _) = 𝟙 _ := by
  rw [rawAction, fiberMap_id, Category.id_comp, Iso.hom_inv_id]

/-- The maps between atlas-module pullbacks preserve composition by cancellation of the intermediate Cartesian comparison. -/
private theorem rawAction_comp (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b c : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (β : (F.map b.op.toLoc).toFunctor.obj x ⟶ (F.map c.op.toLoc).toFunctor.obj x) :
    rawAction E hCart hCoh x a b α ≫ rawAction E hCart hCoh x b c β =
      rawAction E hCart hCoh x a c (α ≫ β) := by
  dsimp only [rawAction]
  rw [fiberMap_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Restricting the map between atlas-module pullbacks gives the map constructed from the restricted structural arrow. -/
private theorem rawAction_pullHom (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y Y' : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x)
    (g : Y' ⟶ Y) (ga gb : Y' ⟶ X) (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    pullHom (F := R) (rawAction E hCart hCoh x a b α) g ga gb ha hb =
      rawAction E hCart hCoh x ga gb (pullHom α g ga gb ha hb) := by
  let K := totalModuleFunctor E hCart hCoh
  have hs := congrArg K.map (restrictionArrow_square F x a b α g ga gb ha hb)
  simp only [CategoryTheory.Functor.map_comp] at hs
  rw [← fiberMap_total E hCart hCoh (pullHom α g ga gb ha hb),
    ← fiberMap_total E hCart hCoh α] at hs
  exact action_pullHom_of_squares R (E.module ⟨X,x⟩) a b g ga gb ha hb
    (E.module (CoGrothendieck.domainCartesianLift x a))
    (E.module (CoGrothendieck.domainCartesianLift x b))
    (E.module (CoGrothendieck.domainCartesianLift x ga))
    (E.module (CoGrothendieck.domainCartesianLift x gb))
    (comparison E hCart x a) (comparison E hCart x b)
    (comparison E hCart x ga) (comparison E hCart x gb)
    (fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x)
      (t := (F.map b.op.toLoc).toFunctor.obj x) α)
    (fiberMap E hCart hCoh (s := (F.map ga.op.toLoc).toFunctor.obj x)
      (t := (F.map gb.op.toLoc).toFunctor.obj x) (pullHom α g ga gb ha hb))
    (K.map (restrictionArrow F x a g ga ha)) (K.map (restrictionArrow F x b g gb hb))
    (comparison_restriction E hCart hCoh x a g ga ha)
    (comparison_restriction E hCart hCoh x b g gb hb) hs

/-- The inverse Cartesian transition on a vertical arrow, followed by the pullback unit, identifies its source and target modules. -/
def fiberIso (hCart : E.IsCartesian) {Y : Scheme.{u}}
    {s t : F.obj (.mk (op Y))} (α : s ⟶ t) :
    E.module ⟨Y,s⟩ ≅ E.module ⟨Y,t⟩ := by
  letI := hCart ((CoGrothendieck.ι F Y).map α)
  exact (asIso (E.transition ((CoGrothendieck.ι F Y).map α))).symm ≪≫
    (Scheme.Modules.pullbackId Y).app (E.module ⟨Y,t⟩)

/-- For an invertible structural arrow, its normalized module map is the inverse of the module isomorphism assigned to its inverse arrow. -/
theorem fiberMap_inverse (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {Y : Scheme.{u}} {s t : F.obj (.mk (op Y))} (α : s ⟶ t) [IsIso α] :
    fiberMap E hCart hCoh (s := s) (t := t) α =
      (fiberIso E hCart (s := t) (t := s) (inv α)).inv := by
  apply (cancel_mono (fiberIso E hCart (s := t) (t := s) (inv α)).hom).1
  change fiberMap E hCart hCoh (s := s) (t := t) α ≫
      fiberMap E hCart hCoh (s := t) (t := s) (inv α) =
    (fiberIso E hCart (s := t) (t := s) (inv α)).inv ≫
      (fiberIso E hCart (s := t) (t := s) (inv α)).hom
  rw [← fiberMap_comp, IsIso.hom_inv_id, fiberMap_id, Iso.inv_hom_id]

/-- The source transition, inverse pullback unit, transition along the inverse structural arrow, and inverse target transition map between atlas-module pullbacks. -/
private def originalAction (hCart : E.IsCartesian)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    (Scheme.Modules.pullback a).obj (E.module ⟨X,x⟩) ⟶
      (Scheme.Modules.pullback b).obj (E.module ⟨X,x⟩) := by
  letI := hF Y
  letI := hCart (CoGrothendieck.cartesianLift x b)
  exact E.transition (CoGrothendieck.cartesianLift x a) ≫
    (Scheme.Modules.pullbackId Y).inv.app
      (E.module (CoGrothendieck.domainCartesianLift x a)) ≫
    E.transition ((CoGrothendieck.ι F Y).map (inv α)) ≫
    inv (E.transition (CoGrothendieck.cartesianLift x b))

/-- For groupoid-valued tests, the formula using the inverse structural arrow equals the forward normalized fiber-map formula. -/
private theorem originalAction_eq_rawAction (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    originalAction E hCart hF x a b α = rawAction E hCart hCoh x a b α := by
  letI := hF Y
  dsimp only [rawAction]
  rw [fiberMap_inverse]
  simp only [originalAction, comparison, fiberIso, Iso.trans_inv, Iso.symm_inv,
    asIso_hom, Category.assoc]
  rfl

end StackModuleAtlasActionConstruction
namespace StackAtlasModuleAction
open StackModuleAtlasActionConstruction
variable {F : StackGeometry.SchemePF.{u}}

/-- An original quasi-coherent Cartesian module on all stack tests induces
its genuine atlas action. Every action equation is derived from its original
identity and composition equations. -/
def ofModuleOnStackData (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) : StackAtlasModuleAction F x where
  module := ⟨E.module ⟨X,x⟩, hQC ⟨X,x⟩⟩
  hom a b α := ObjectProperty.homMk (originalAction E hCart hF x a b α)
  hom_id a := by
    apply ObjectProperty.hom_ext
    change originalAction E hCart hF x a a (𝟙 _) = 𝟙 _
    rw [originalAction_eq_rawAction E hCart hCoh, rawAction_id]
  hom_comp a b c α β := by
    apply ObjectProperty.hom_ext
    change originalAction E hCart hF x a b α ≫ originalAction E hCart hF x b c β =
      originalAction E hCart hF x a c (α ≫ β)
    rw [originalAction_eq_rawAction E hCart hCoh,
      originalAction_eq_rawAction E hCart hCoh,
      originalAction_eq_rawAction E hCart hCoh, rawAction_comp]
  pullHom_hom a b α g ga gb ha hb := by
    subst ga
    subst gb
    apply ObjectProperty.hom_ext
    change pullHom (F := R) (originalAction E hCart hF x a b α) g (g ≫ a) (g ≫ b) rfl rfl =
      originalAction E hCart hF x (g ≫ a) (g ≫ b) (pullHom α g (g ≫ a) (g ≫ b) rfl rfl)
    rw [originalAction_eq_rawAction E hCart hCoh,
      originalAction_eq_rawAction E hCart hCoh, rawAction_pullHom]

/-- The atlas action uses the original vertical structural arrow and the
original Cartesian transitions, including the native pullback unit. -/
theorem ofModuleOnStackData_hom (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    letI := hF Y
    letI := hCart (CoGrothendieck.cartesianLift x b)
    ((ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α).hom =
      E.transition (CoGrothendieck.cartesianLift x a) ≫
        (Scheme.Modules.pullbackId Y).inv.app
          (E.module (CoGrothendieck.domainCartesianLift x a)) ≫
        E.transition ((CoGrothendieck.ι F Y).map (inv α)) ≫
        inv (E.transition (CoGrothendieck.cartesianLift x b)) := by
  rfl

/-- Forward form of the action through the original normalized fiber map.
This form composes with comparisons between different stack tests. -/
theorem ofModuleOnStackData_hom_forward (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    ((ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α).hom =
      (comparison E hCart x a).hom ≫
        fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x)
          (t := (F.map b.op.toLoc).toFunctor.obj x) α ≫
            (comparison E hCart x b).inv :=
  originalAction_eq_rawAction E hCart hCoh hF x a b α

end StackAtlasModuleAction
end SHIGURE.SchemeDescent
