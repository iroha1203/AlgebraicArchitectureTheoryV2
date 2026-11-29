import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleMaps
import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasRecovery
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionDefinitions
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleNativeReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleOriginalRecovery
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourcePullback
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourceTest
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransportReadout
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleTransitionReadout

/-! # Descended maps to an original Cartesian ambient module

An original equivariant atlas map is descended on each genuine lifting
cover and followed by recovery of the original ambient module. Cover
components retain that map and its original structural comparisons.
-/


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

/-- Forgetting a stable object property preserves the forward pseudofunctor composition frame. -/
private theorem property_comp_hom {B : Type*} [Bicategory B]
    {P : Pseudofunctor B Cat} (W : P.ObjectProperty) [W.IsClosedUnderMapObj]
    {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    (M : W.Obj X) :
    ((W.fullsubcategory.mapComp' f g fg h).hom.toNatTrans.app M).hom =
      (P.mapComp' f g fg h).hom.toNatTrans.app M.obj := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  exact congrArg (fun m => m.hom) (W.mapComp_hom_app f g M)

/-- Forgetting a stable object property preserves the inverse pseudofunctor composition frame. -/
private theorem property_comp_inv {B : Type*} [Bicategory B]
    {P : Pseudofunctor B Cat} (W : P.ObjectProperty) [W.IsClosedUnderMapObj]
    {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    (M : W.Obj X) :
    ((W.fullsubcategory.mapComp' f g fg h).inv.toNatTrans.app M).hom =
      (P.mapComp' f g fg h).inv.toNatTrans.app M.obj := by
  subst fg
  rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp]
  exact congrArg (fun m => m.hom) (W.mapComp_inv_app f g M)

/-- The quasi-coherent composition frame reads the native forward module comparison. -/
private theorem forget_comp_hom {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : Q.obj X) :
    ((Q.mapComp' f g fg h).hom.toNatTrans.app M).hom =
      (R.mapComp' f g fg h).hom.toNatTrans.app M.obj := by
  letI : quasiCoherentModulesProperty.{u}.IsClosedUnderMapObj :=
    ⟨fun coherent f => IsQuasiCoherentModule.pullback (f := f.as.unop) coherent⟩
  exact property_comp_hom quasiCoherentModulesProperty f g fg h M

/-- Forgetting quasi-coherence preserves the inverse composition component. -/
theorem forget_comp_inv {X Y Z : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : Q.obj X) :
    ((Q.mapComp' f g fg h).inv.toNatTrans.app M).hom =
      (R.mapComp' f g fg h).inv.toNatTrans.app M.obj := by
  letI : quasiCoherentModulesProperty.{u}.IsClosedUnderMapObj :=
    ⟨fun coherent f => IsQuasiCoherentModule.pullback (f := f.as.unop) coherent⟩
  exact property_comp_inv quasiCoherentModulesProperty f g fg h M

/-- Forgetting quasi-coherence commutes with pullback of a module morphism. -/
private theorem forget_map {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : Q.obj (.mk (op X))} (m : M ⟶ N) :
    ((Q.map f.op.toLoc).toFunctor.map m).hom =
      (R.map f.op.toLoc).toFunctor.map m.hom := rfl

/-- A descended-map chart square and a recovery factorization give the ambient chart formula. -/
private theorem ambient_chart_composite {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) {S T U : C} {V W : D} (a : S ⟶ T) (b : T ⟶ U)
    (d : P.obj S ⟶ V) (e : P.obj T ⟶ W) (k : V ⟶ W) (r : W ⟶ P.obj U)
    (ha : P.map a ≫ e = d ≫ k) (hb : P.map b = e ≫ r) :
    P.map (a ≫ b) = d ≫ k ≫ r := by
  rw [P.map_comp, hb, ← Category.assoc, ha, Category.assoc]

/-- The fully faithful lift of a conjugated chart morphism satisfies its prescribed comparison. -/
private theorem ff_preimage_square {C D : Type*} [Category C] [Category D]
    (J : C ⥤ D) (ff : J.FullyFaithful) {M N : C} {U V : D}
    (a : J.obj M ≅ U) (b : J.obj N ≅ V) (k : U ⟶ V) :
    J.map (ff.preimage (a.hom ≫ k ≫ b.inv)) ≫ b.hom = a.hom ≫ k := by
  rw [ff.map_preimage]
  simp only [Category.assoc, b.inv_hom_id, Category.comp_id]

/-- Two lifts of the same framed morphism commute with their source and target isomorphisms. -/
private theorem ff_lifted_square {C D : Type*} [Category C] [Category D]
    (J : C ⥤ D) (ff : J.FullyFaithful)
    {M N M' N' : C} {U V : D}
    (a : J.obj M ≅ U) (b : J.obj N ≅ V)
    (c : J.obj M' ≅ U) (d : J.obj N' ≅ V)
    (sa : M ≅ M') (sb : N ≅ N') (u : M ⟶ N) (v : M' ⟶ N') (k : U ⟶ V)
    (hsa : J.map sa.hom ≫ c.hom = a.hom)
    (hsb : J.map sb.hom ≫ d.hom = b.hom)
    (hu : J.map u ≫ b.hom = a.hom ≫ k)
    (hv : J.map v ≫ d.hom = c.hom ≫ k) :
    u ≫ sb.hom = sa.hom ≫ v := by
  apply ff.map_injective
  apply (cancel_mono d.hom).1
  simp only [Functor.map_comp, Category.assoc]
  rw [hsb, hv, ← Category.assoc, hsa, hu]

/-- Transfers a framed morphism square through the base-change natural isomorphism. -/
private theorem basechange_map_square {C D C' D' : Type*}
    [Category C] [Category D] [Category C'] [Category D']
    (J : C ⥤ D) (K : D ⥤ D') (L : C ⥤ C') (J' : C' ⥤ D')
    (bc : J ⋙ K ≅ L ⋙ J') {M N : C} {U V : D} {U' V' : D'}
    (a : J.obj M ≅ U) (b : J.obj N ≅ V)
    (c : K.obj U ≅ U') (d : K.obj V ≅ V')
    (u : M ⟶ N) (k : U ⟶ V) (k' : U' ⟶ V')
    (hu : J.map u ≫ b.hom = a.hom ≫ k)
    (hk : K.map k ≫ d.hom = c.hom ≫ k') :
    J'.map (L.map u) ≫ (bc.symm.app N ≪≫ K.mapIso b ≪≫ d).hom =
      (bc.symm.app M ≪≫ K.mapIso a ≪≫ c).hom ≫ k' := by
  have hp : J'.map (L.map u) ≫ bc.inv.app N = bc.inv.app M ≫ K.map (J.map u) :=
    bc.inv.naturality u
  change J'.map (L.map u) ≫ (bc.inv.app N ≫ K.map b.hom ≫ d.hom) =
    (bc.inv.app M ≫ K.map a.hom ≫ c.hom) ≫ k'
  rw [← Category.assoc (J'.map (L.map u)) (bc.inv.app N), hp]
  simp only [Category.assoc]
  rw [← Category.assoc (K.map (J.map u)) (K.map b.hom), ← K.map_comp, hu, K.map_comp]
  simp only [Category.assoc]
  rw [hk]

/-- Pastes adjacent comparison squares to obtain the square for the composite frames. -/
private theorem compose_squares {C : Type*} [Category C]
    {S T U V W Z : C} (u : S ⟶ T) (a : S ⟶ U) (b : T ⟶ V)
    (v : U ⟶ V) (c : U ⟶ W) (d : V ⟶ Z) (w : W ⟶ Z)
    (h₁ : u ≫ b = a ≫ v) (h₂ : v ≫ d = c ≫ w) :
    u ≫ (b ≫ d) = (a ≫ c) ≫ w := by
  rw [← Category.assoc, h₁]
  simp only [Category.assoc]
  rw [h₂]

/-- The fully faithful preimage of a framed isomorphism keeps its chart comparison. -/
private theorem ff_iso_comparison {C D : Type*} [Category C] [Category D]
    (J : C ⥤ D) (ff : J.FullyFaithful) {M N : C} {U V : D}
    (a : J.obj M ≅ U) (k : U ≅ V) (b : J.obj N ≅ V) :
    J.map (ff.preimageIso (a ≪≫ k ≪≫ b.symm)).hom ≫ b.hom = a.hom ≫ k.hom := by
  change J.map (ff.preimage _) ≫ b.hom = _
  rw [ff.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, b.inv_hom_id, Category.comp_id]

/-- Comparison equations identify the images of the two framed composites. -/
private theorem mapped_lifted_square {C D : Type*} [Category C] [Category D]
    (J : C ⥤ D) {M N M' N' : C} {U V : D}
    (a : J.obj M ≅ U) (b : J.obj N ≅ V)
    (c : J.obj M' ≅ U) (d : J.obj N' ≅ V)
    (sa : M ≅ M') (sb : N ≅ N') (u : M ⟶ N) (v : M' ⟶ N') (k : U ⟶ V)
    (hsa : J.map sa.hom ≫ c.hom = a.hom)
    (hsb : J.map sb.hom ≫ d.hom = b.hom)
    (hu : J.map u ≫ b.hom = a.hom ≫ k)
    (hv : J.map v ≫ d.hom = c.hom ≫ k) :
    J.map (u ≫ sb.hom) = J.map (sa.hom ≫ v) := by
  apply (cancel_mono d.hom).1
  simp only [Functor.map_comp, Category.assoc]
  rw [hsb, hv, ← Category.assoc, hsa, hu]

/-- Reorients a morphism square along the inverse source and target isomorphisms. -/
private theorem inverse_square {C : Type*} [Category C]
    {M N M' N' : C} (a : M ≅ M') (b : N ≅ N')
    (u : M ⟶ N) (v : M' ⟶ N') (h : u ≫ b.hom = a.hom ≫ v) :
    v ≫ b.inv = a.inv ≫ u := by
  apply (cancel_epi a.hom).1
  rw [← Category.assoc a.hom v, ← h]
  simp only [Category.assoc, b.hom_inv_id, Category.comp_id, a.hom_inv_id_assoc]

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

namespace AtlasAmbientRecovery

/-- Mixed fiber morphisms commute with restriction arrows in the Grothendieck construction. -/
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
private def crossIso (hCart : E.IsCartesian)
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
private theorem crossIso_hom (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂) :
    (crossIso E hCart x₁ x₂ a b α).hom = crossHom E hCart hCoh x₁ x₂ a b α := by
  simp only [crossIso, crossHom, Iso.trans_hom, Iso.symm_hom]
  rfl

/-- Composition of the mixed-test comparisons follows from original module coherence. -/
private theorem crossHom_comp (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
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
  unfold crossHom
  have hm := mixedAction_pullHom_of_squares R (E.module ⟨X₁,x₁⟩) (E.module ⟨X₂,x₂⟩)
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
  with_reducible exact hm


/-- Pullback reads the mixed comparison through the native composition frames and restricted
fiber map. -/
private theorem crossIso_pullback_reading (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y Y' : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂)
    (g : Y' ⟶ Y) (ga : Y' ⟶ X₁) (gb : Y' ⟶ X₂)
    (ha : g ≫ a = ga) (hb : g ≫ b = gb) :
    (R.map g.op.toLoc).toFunctor.map (crossIso E hCart x₁ x₂ a b α).hom =
      (R.mapComp' a.op.toLoc g.op.toLoc ga.op.toLoc
        (congrArg (fun f => f.op.toLoc) ha)).inv.toNatTrans.app (E.module ⟨X₁,x₁⟩) ≫
      crossHom E hCart hCoh x₁ x₂ ga gb (pullHom α g ga gb ha hb) ≫
      (R.mapComp' b.op.toLoc g.op.toLoc gb.op.toLoc
        (congrArg (fun f => f.op.toLoc) hb)).hom.toNatTrans.app (E.module ⟨X₂,x₂⟩) := by
  have h := mapped_of_pullHom R (E.module ⟨X₁,x₁⟩) (E.module ⟨X₂,x₂⟩) a b
    (crossHom E hCart hCoh x₁ x₂ a b α) g ga gb ha hb
    (crossHom E hCart hCoh x₁ x₂ ga gb (pullHom α g ga gb ha hb))
    (crossHom_pullHom E hCart hCoh x₁ x₂ a b α g ga gb ha hb)
  exact (congrArg (R.map g.op.toLoc).toFunctor.map
    (crossIso_hom E hCart hCoh x₁ x₂ a b α)).trans h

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


/-- The mixed comparison of identical pullbacks is the identity by the original fiber-map
coherence. -/
private theorem crossHom_id (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a : Y ⟶ X) :
    crossHom E hCart hCoh x x a a (𝟙 _) = 𝟙 _ := by
  unfold crossHom
  rw [fiberMap_id]
  simp only [Category.id_comp, Iso.hom_inv_id]


end AtlasAmbientRecovery

/-- Cancels the forward isomorphism in a comparison triangle to give its inverse-frame formula. -/
private theorem inverse_triangle {C : Type*} [Category C]
    {A B D : C} (e : A ≅ B) (k : B ⟶ D) (l : A ⟶ D)
    (h : e.hom ≫ k = l) : e.inv ≫ l = k := by
  rw [← h, e.inv_hom_id_assoc]

namespace AtlasAmbientRecovery
variable {F : StackGeometry.SchemePF.{u}} (E : ModuleOnStackData F)

/-- The mixed module map recovers the image of the original total-category arrow after Cartesian
lift. -/
private theorem crossHom_total (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y : Scheme.{u}}
    (x₁ : F.obj (.mk (op X₁))) (x₂ : F.obj (.mk (op X₂)))
    (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ⟶ (F.map b.op.toLoc).toFunctor.obj x₂) :
    (CoGrothendieck.ι R Y).map (crossHom E hCart hCoh x₁ x₂ a b α) ≫
        CoGrothendieck.cartesianLift (F := R) (E.module ⟨X₂,x₂⟩) b =
      (CoGrothendieck.ι R Y).map (comparison E hCart x₁ a).hom ≫
        (totalModuleFunctor E hCart hCoh).map
          ((CoGrothendieck.ι F Y).map α ≫ CoGrothendieck.cartesianLift x₂ b) := by
  have hb := inverse_triangle ((CoGrothendieck.ι R Y).mapIso (comparison E hCart x₂ b))
    ((totalModuleFunctor E hCart hCoh).map (CoGrothendieck.cartesianLift x₂ b))
    (CoGrothendieck.cartesianLift (F := R) (E.module ⟨X₂,x₂⟩) b)
    (comparison_lift E hCart hCoh x₂ b)
  dsimp only [CategoryTheory.Functor.mapIso_inv] at hb
  dsimp only [crossHom]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [hb, fiberMap_total E hCart hCoh α, ← CategoryTheory.Functor.map_comp]

/-- The mixed comparison of a structural test arrow is its fiber map under the total module
functor. -/
private theorem crossHom_stackPullFiber (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) {Y : Scheme.{u}}
    (q : Y ⟶ T'.base) :
    crossHom E hCart hCoh T'.fiber T.fiber q (q ≫ f.base)
        (stackPullFiber f q (q ≫ f.base) rfl) =
      stackPullFiber ((totalModuleFunctor E hCart hCoh).map f) q (q ≫ f.base) rfl := by
  apply vertical_injective (P := R)
  apply cartesian_right_cancel _ _
    (CoGrothendieck.cartesianLift (F := R) (E.module T) (q ≫ f.base)) (by rfl)
  rw [crossHom_total E hCart hCoh, stackPullFiber_triangle,
    CategoryTheory.Functor.map_comp, ← Category.assoc, comparison_lift]
  exact (stackPullFiber_triangle ((totalModuleFunctor E hCart hCoh).map f)
    q (q ≫ f.base) rfl).symm

/-- The reverse mixed comparison of an invertible structural fiber reads the original module
transition. -/
private theorem crossHom_structural_inv (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {T T' : CoGrothendieck F} (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}}
    (q : Y ⟶ T'.base) :
    crossHom E hCart hCoh T.fiber T'.fiber (q ≫ f.base) q
        (stackPullFiberIso f q (q ≫ f.base) rfl).inv =
      (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc).hom.toNatTrans.app
          (E.module T) ≫ (R.map q.op.toLoc).toFunctor.map (E.transition f) := by
  letI := hCart f
  let e := crossIso E hCart T'.fiber T.fiber q (q ≫ f.base)
    (stackPullFiberIso f q (q ≫ f.base) rfl).hom
  haveI : IsIso (crossHom E hCart hCoh T'.fiber T.fiber q (q ≫ f.base)
      (stackPullFiberIso f q (q ≫ f.base) rfl).hom) := by
    rw [← crossIso_hom E hCart hCoh]
    infer_instance
  apply (cancel_mono (crossHom E hCart hCoh T'.fiber T.fiber q (q ≫ f.base)
    (stackPullFiberIso f q (q ≫ f.base) rfl).hom)).1
  rw [crossHom_comp, Iso.inv_hom_id, crossHom_id,
    stackPullFiberIso_hom, crossHom_stackPullFiber E hCart hCoh]
  change 𝟙 _ = (_ ≫ (R.map q.op.toLoc).toFunctor.map (E.transition f)) ≫
    ((R.map q.op.toLoc).toFunctor.map (inv (E.transition f)) ≫ _)
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  change 𝟙 _ = (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc).hom.toNatTrans.app
    (E.module T) ≫ (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc).inv.toNatTrans.app (E.module T)
  exact (Cat.Hom.hom_inv_id_toNatTrans_app _ _).symm

end AtlasAmbientRecovery

/-- The native linear test frame factors through the descended test frame and the inverse leg
comparison. -/
private theorem native_linear_hom {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T) (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (s.linearTestIsoAt A q i a ha r hr).hom.hom =
      (s.descendedTestIso A q i a ha).hom.hom ≫
        (R.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
          (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app A.module.obj := by
  have h := congrArg (fun m => m.hom) (s.linearTestIsoAt_hom A q i a ha r hr)
  change (s.linearTestIsoAt A q i a ha r hr).hom.hom =
    (s.descendedTestIso A q i a ha).hom.hom ≫
      ((Q.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
        (congrArg (fun k => k.op.toLoc) hr)).inv.toNatTrans.app A.module).hom at h
  exact h.trans (congrArg ((s.descendedTestIso A q i a ha).hom.hom ≫ ·)
    (forget_comp_inv _ _ _ _ A.module))

/-- The original Cartesian action reads its normalized mixed-test map. -/
theorem originalAction_cross {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent)
    (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (a b : Y ⟶ X)
    (α : (F.map a.op.toLoc).toFunctor.obj x ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    ((StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x).hom a b α).hom =
      AtlasAmbientRecovery.crossHom E hCart hCoh x x a b α := by
  unfold AtlasAmbientRecovery.crossHom
  exact StackAtlasModuleAction.ofModuleOnStackData_hom_forward E hQC hCart hCoh hF x a b α

/-- Canonical descent of a global object has the pseudofunctor composition frame as its test
comparison. -/
private theorem canonicalTest_hom {C : Type*} [Category C]
    (P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S : C}
    {ι : Type*} {V : ι → C} (f : ∀ i, V i ⟶ S)
    (M : P.obj (.mk (op S))) {Y : C} (q : Y ⟶ S)
    (i : ι) (a : Y ⟶ V i) (ha : a ≫ f i = q) :
    (atlasDescentTestIso P (Iso.refl ((P.toDescentData f).obj M)) q i a ha).hom =
      (P.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app M := by
  rw [atlasDescentTestIso_hom]
  change _ ≫ (P.map a.op.toLoc).toFunctor.map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Cancels a common codomain frame to expose the recovered native morphism. -/
private theorem cancel_frame {C : Type*} [Category C]
    {U V A B D : C} (m : U ⟶ V) (l : U ⟶ A)
    (c : B ≅ A) (d : V ≅ D) (k : A ⟶ D) (v : B ⟶ V)
    (h : m ≫ d.hom = l ≫ k) (hk : k = c.inv ≫ v ≫ d.hom) :
    m = (l ≫ c.inv) ≫ v := by
  apply (cancel_mono d.hom).1
  rw [h, hk]
  simp only [Category.assoc]

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {T : CoGrothendieck F} (s : StackAtlasLocalLifts F x T)

/-- The recovered module comparison has the specified descent component on each test of a
lifting chart. -/
private theorem recovery_test (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q) :
    (Q.map q.op.toLoc).toFunctor.map
        (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom ≫
      (Q.mapComp' (s.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
        (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app ⟨E.module T,hQC T⟩ =
      (s.descendedTestIso
        (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) q i a ha).hom ≫
      (Q.map a.op.toLoc).toFunctor.map
        ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i) := by
  have ht := atlasDescentMap_test Q
    (s.descendedModuleComparison (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x))
    (Iso.refl ((fppfModuleComparison s.cover).obj ⟨E.module T,hQC T⟩))
    (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom
    (E.atlasDescentIso hQC hCart hCoh hF x s).hom
    (fun i => by
      change _ ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact E.atlasQuasiCoherentModuleIso_local hQC hCart hCoh hF x s i)
    q i a ha
  rw [canonicalTest_hom] at ht
  dsimp only [StackAtlasLocalLifts.descendedTestIso]
  exact ht

/-- Each ambient descent component is the mixed comparison from its original atlas leg. -/
private theorem atlasDescentIso_crossHom (i : s.cover.I₀) :
    ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i).hom =
      AtlasAmbientRecovery.crossHom E hCart hCoh x T.fiber
        (s.leg i) (s.cover.f i) (s.comparison i).hom := by
  have hc := AtlasAmbientRecovery.crossIso_hom_inverse E hCart hCoh
    x T.fiber (s.leg i) (s.cover.f i) (s.comparison i)
  rw [AtlasAmbientRecovery.crossIso_hom E hCart hCoh] at hc
  have he := E.atlasDescentIso_hom hQC hCart hCoh hF x s i
  exact he.trans hc.symm

/-- Recovery on an arbitrary test is the original mixed fiber comparison
following the original atlas linear frame. -/
theorem atlasModuleIso_linearTestAt {Y : Scheme.{u}}
    (q : Y ⟶ T.base) (i : s.cover.I₀)
    (a : Y ⟶ s.cover.X i) (ha : a ≫ s.cover.f i = q)
    (r : Y ⟶ X) (hr : a ≫ s.leg i = r) :
    (R.map q.op.toLoc).toFunctor.map (E.atlasModuleIso hQC hCart hCoh hF x s).hom =
      (s.linearTestIsoAt (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)
        q i a ha r hr).hom.hom ≫
      AtlasAmbientRecovery.crossHom E hCart hCoh x T.fiber r q
        (s.comparisonOnTest q i a ha r hr).hom := by
  have ht := congrArg (fun m => m.hom) (s.recovery_test E hQC hCart hCoh hF q i a ha)
  change _ ≫ ((Q.mapComp' (s.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
    (congrArg (fun k => k.op.toLoc) ha)).hom.toNatTrans.app ⟨E.module T,hQC T⟩).hom = _ at ht
  change _ ≫ _ = (s.descendedTestIso
    (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) q i a ha).hom.hom ≫
    ((Q.map a.op.toLoc).toFunctor.map ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i)).hom at ht
  rw [forget_comp_hom] at ht
  simp only [forget_map] at ht
  rw [s.atlasDescentIso_crossHom E hQC hCart hCoh hF] at ht
  have hk := AtlasAmbientRecovery.crossIso_pullback_reading E hCart hCoh
    x T.fiber (s.leg i) (s.cover.f i) (s.comparison i).hom a r q hr ha
  rw [AtlasAmbientRecovery.crossIso_hom E hCart hCoh] at hk
  have hres := cancel_frame _ _
    ((Cat.Hom.toNatIso (R.mapComp' (s.leg i).op.toLoc a.op.toLoc r.op.toLoc
      (congrArg (fun k => k.op.toLoc) hr))).app (E.module ⟨X,x⟩))
    ((Cat.Hom.toNatIso (R.mapComp' (s.cover.f i).op.toLoc a.op.toLoc q.op.toLoc
      (congrArg (fun k => k.op.toLoc) ha))).app (E.module T))
    _ _ ht hk
  have hl := native_linear_hom s
    (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x) q i a ha r hr
  have he : (E.atlasModuleIso hQC hCart hCoh hF x s).hom =
      (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom.hom := rfl
  have hβ : (s.comparisonOnTest q i a ha r hr).hom =
      pullHom (s.comparison i).hom a r q hr ha := rfl
  have hframe := congrArg₂ (fun l k => l ≫ k) hl.symm
    (congrArg (AtlasAmbientRecovery.crossHom E hCart hCoh x T.fiber r q) hβ.symm)
  exact (congrArg (R.map q.op.toLoc).toFunctor.map he).trans (hres.trans hframe)

end StackAtlasLocalLifts

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T) {A B : StackAtlasModuleAction F x}

/-- The actual descended map has its specified descent-data square. -/
theorem descendedMap_comparison (m : StackAtlasModuleAction.Hom A B) :
    (fppfModuleComparison s.cover).map (s.descendedMap m) ≫
        (s.descendedModuleComparison B).hom =
      (s.descendedModuleComparison A).hom ≫ s.moduleDescentMap m :=
  ff_preimage_square (fppfModuleComparison s.cover)
    (fppfModuleComparison_fullyFaithful s.cover)
    (s.descendedModuleComparison A) (s.descendedModuleComparison B) (s.moduleDescentMap m)

/-- Chartwise base-change comparisons commute with the original equivariant atlas morphism. -/
private theorem moduleDescentPullbackIso_map
    (m : StackAtlasModuleAction.Hom A B) {Y : Scheme.{u}} (p : Y ⟶ T.base) :
    (fppfDescentBaseChange s.cover p).map (s.moduleDescentMap m) ≫
        (s.moduleDescentPullbackIso B p).hom =
      (s.moduleDescentPullbackIso A p).hom ≫ (s.pullback p).moduleDescentMap m := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  change (Q.map (s.cover.pullbackHom p i).op.toLoc).toFunctor.map
      ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom) ≫
        (s.moduleDescentPullbackIso B p).hom.hom i =
    (s.moduleDescentPullbackIso A p).hom.hom i ≫
      (Q.map (s.cover.pullbackHom p i ≫ s.leg i).op.toLoc).toFunctor.map m.hom
  rw [moduleDescentPullbackIso_hom, moduleDescentPullbackIso_hom]
  exact Q.mapComp'_inv_naturality _ _ _ rfl m.hom

/-- Base change carries the descended morphism to the map of the pulled-back module descent
data. -/
private theorem descendedPullbackComparison_map
    (m : StackAtlasModuleAction.Hom A B) {Y : Scheme.{u}} (p : Y ⟶ T.base) :
    (fppfModuleComparison (s.cover.pullback₁ p)).map
        ((Q.map p.op.toLoc).toFunctor.map (s.descendedMap m)) ≫
          (s.descendedPullbackComparison B p).hom =
      (s.descendedPullbackComparison A p).hom ≫ (s.pullback p).moduleDescentMap m := by
  unfold descendedPullbackComparison
  exact basechange_map_square (fppfModuleComparison s.cover)
    (fppfDescentBaseChange s.cover p) (Q.map p.op.toLoc).toFunctor
    (fppfModuleComparison (s.cover.pullback₁ p)) (fppfComparisonBaseChange s.cover p)
    (s.descendedModuleComparison A) (s.descendedModuleComparison B)
    (s.moduleDescentPullbackIso A p) (s.moduleDescentPullbackIso B p)
    (s.descendedMap m) (s.moduleDescentMap m) ((s.pullback p).moduleDescentMap m)
    (s.descendedMap_comparison m) (s.moduleDescentPullbackIso_map m p)

/-- Applying fppf descent to the pullback isomorphism recovers the chosen descent-data
comparison. -/
private theorem descendedPullbackIso_comparison (A : StackAtlasModuleAction F x)
    {Y : Scheme.{u}} (p : Y ⟶ T.base) :
    (fppfModuleComparison (s.cover.pullback₁ p)).map (s.descendedPullbackIso A p).hom ≫
        ((s.pullback p).descendedModuleComparison A).hom =
      (s.descendedPullbackComparison A p).hom := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact s.descendedPullbackIso_local A p i

/-- Pullback of the actual source descent comparison is natural in
the original equivariant atlas map, without source pullback linearity as input. -/
theorem descendedMap_pullback (m : StackAtlasModuleAction.Hom A B)
    {Y : Scheme.{u}} (p : Y ⟶ T.base) :
    (Q.map p.op.toLoc).toFunctor.map (s.descendedMap m) ≫
        (s.descendedPullbackIso B p).hom =
      (s.descendedPullbackIso A p).hom ≫ (s.pullback p).descendedMap m := by
  exact ff_lifted_square (fppfModuleComparison (s.cover.pullback₁ p))
    (fppfModuleComparison_fullyFaithful (s.cover.pullback₁ p))
    (s.descendedPullbackComparison A p) (s.descendedPullbackComparison B p)
    ((s.pullback p).descendedModuleComparison A) ((s.pullback p).descendedModuleComparison B)
    (s.descendedPullbackIso A p) (s.descendedPullbackIso B p)
    ((Q.map p.op.toLoc).toFunctor.map (s.descendedMap m)) ((s.pullback p).descendedMap m)
    ((s.pullback p).moduleDescentMap m)
    (s.descendedPullbackIso_comparison A p) (s.descendedPullbackIso_comparison B p)
    (s.descendedPullbackComparison_map m p) ((s.pullback p).descendedMap_comparison m)

/-- Changing the test fiber transports the descent morphism through its identity component
comparisons. -/
private theorem transportDataIso_map (m : StackAtlasModuleAction.Hom A B)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) :
    s.moduleDescentMap m ≫ (s.transportDataIso B e).hom =
      (s.transportDataIso A e).hom ≫ (s.transport e).moduleDescentMap m := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  change (Q.map (s.leg i).op.toLoc).toFunctor.map m.hom ≫
      (s.transportDataIso B e).hom.hom i =
    (s.transportDataIso A e).hom.hom i ≫ (Q.map (s.leg i).op.toLoc).toFunctor.map m.hom
  rw [transportDataIso_hom, transportDataIso_hom]
  have hi := (Category.comp_id ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom)).trans
    (Category.id_comp ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom)).symm
  with_reducible exact hi

/-- The lifted fiber-transport isomorphism preserves the original descent-data comparison. -/
private theorem descendedTransportIso_comparison (A : StackAtlasModuleAction F x)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) :
    (fppfModuleComparison s.cover).map (s.descendedTransportIso A e).hom ≫
        ((s.transport e).descendedModuleComparison A).hom =
      (s.descendedModuleComparison A).hom ≫ (s.transportDataIso A e).hom :=
  ff_iso_comparison (fppfModuleComparison s.cover)
    (fppfModuleComparison_fullyFaithful s.cover)
    (s.descendedModuleComparison A) (s.transportDataIso A e)
    ((s.transport e).descendedModuleComparison A)

/-- Transport of the actual test point is natural in the original atlas map. -/
theorem descendedMap_transport (m : StackAtlasModuleAction.Hom A B)
    {t : F.obj (.mk (op T.base))} (e : T.fiber ≅ t) :
    s.descendedMap m ≫ (s.descendedTransportIso B e).hom =
      (s.descendedTransportIso A e).hom ≫ (s.transport e).descendedMap m := by
  have h := compose_squares
    ((fppfModuleComparison s.cover).map (s.descendedMap m))
    (s.descendedModuleComparison A).hom (s.descendedModuleComparison B).hom
    (s.moduleDescentMap m) (s.transportDataIso A e).hom (s.transportDataIso B e).hom
    ((s.transport e).moduleDescentMap m)
    (s.descendedMap_comparison m) (s.transportDataIso_map m e)
  exact ff_lifted_square (fppfModuleComparison s.cover)
    (fppfModuleComparison_fullyFaithful s.cover)
    (s.descendedModuleComparison A ≪≫ s.transportDataIso A e)
    (s.descendedModuleComparison B ≪≫ s.transportDataIso B e)
    ((s.transport e).descendedModuleComparison A) ((s.transport e).descendedModuleComparison B)
    (s.descendedTransportIso A e) (s.descendedTransportIso B e)
    (s.descendedMap m) ((s.transport e).descendedMap m) ((s.transport e).moduleDescentMap m)
    (s.descendedTransportIso_comparison A e) (s.descendedTransportIso_comparison B e)
    h ((s.transport e).descendedMap_comparison m)

/-- Restriction to the first summand of a union of lifting covers commutes with the atlas
morphism. -/
private theorem descendedMap_sumLeft (t : StackAtlasLocalLifts F x T)
    (m : StackAtlasModuleAction.Hom A B) :
    (s.sum t).descendedMap m ≫ (s.sumLeftIso t B).hom =
      (s.sumLeftIso t A).hom ≫ s.descendedMap m := by
  apply atlasFppfModule_hom_ext s.cover
  intro i
  exact mapped_lifted_square (Q.map (s.cover.f i).op.toLoc).toFunctor
    ((s.sum t).descendedLocalIso A (.inl i)) ((s.sum t).descendedLocalIso B (.inl i))
    (s.descendedLocalIso A i) (s.descendedLocalIso B i)
    (s.sumLeftIso t A) (s.sumLeftIso t B)
    ((s.sum t).descendedMap m) (s.descendedMap m)
    ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom)
    (s.sumLeftIso_local t A i) (s.sumLeftIso_local t B i)
    ((s.sum t).descendedMap_local m (.inl i)) (s.descendedMap_local m i)

/-- Restriction to the second summand of a union of lifting covers commutes with the atlas
morphism. -/
private theorem descendedMap_sumRight (t : StackAtlasLocalLifts F x T)
    (m : StackAtlasModuleAction.Hom A B) :
    (s.sum t).descendedMap m ≫ (s.sumRightIso t B).hom =
      (s.sumRightIso t A).hom ≫ t.descendedMap m := by
  apply atlasFppfModule_hom_ext t.cover
  intro i
  exact mapped_lifted_square (Q.map (t.cover.f i).op.toLoc).toFunctor
    ((s.sum t).descendedLocalIso A (.inr i)) ((s.sum t).descendedLocalIso B (.inr i))
    (t.descendedLocalIso A i) (t.descendedLocalIso B i)
    (s.sumRightIso t A) (s.sumRightIso t B)
    ((s.sum t).descendedMap m) (t.descendedMap m)
    ((Q.map (t.leg i).op.toLoc).toFunctor.map m.hom)
    (s.sumRightIso_local t A i) (s.sumRightIso_local t B i)
    ((s.sum t).descendedMap_local m (.inr i)) (t.descendedMap_local m i)

/-- Changing genuine lifting covers commutes with descent of the original map. -/
theorem descendedMap_changeLifts (t : StackAtlasLocalLifts F x T)
    (m : StackAtlasModuleAction.Hom A B) :
    s.descendedMap m ≫ (s.changeLifts t B).hom =
      (s.changeLifts t A).hom ≫ t.descendedMap m := by
  have hi := inverse_square (s.sumLeftIso t A) (s.sumLeftIso t B)
    ((s.sum t).descendedMap m) (s.descendedMap m) (s.descendedMap_sumLeft t m)
  have h := compose_squares (s.descendedMap m) (s.sumLeftIso t A).inv
    (s.sumLeftIso t B).inv ((s.sum t).descendedMap m)
    (s.sumRightIso t A).hom (s.sumRightIso t B).hom (t.descendedMap m)
    hi (s.descendedMap_sumRight t m)
  exact h

/-- The comparison for an arbitrary actual test arrow is natural in
the atlas map. This uses descent-data comparisons rather than PBlinear. -/
theorem descendedMap_comparisonAlong {T' : CoGrothendieck F}
    (t : StackAtlasLocalLifts F x T') (m : StackAtlasModuleAction.Hom A B)
    (f : T' ⟶ T) [IsIso f.fiber] :
    (Q.map f.base.op.toLoc).toFunctor.map (s.descendedMap m) ≫
        (s.comparisonAlong t B f).hom =
      (s.comparisonAlong t A f).hom ≫ t.descendedMap m := by
  let e := (asIso f.fiber).symm
  have hp := s.descendedMap_pullback m f.base
  have hv := (s.pullback f.base).descendedMap_transport m e
  have hc := ((s.pullback f.base).transport e).descendedMap_changeLifts t m
  have h₁ := compose_squares
    ((Q.map f.base.op.toLoc).toFunctor.map (s.descendedMap m))
    (s.descendedPullbackIso A f.base).hom (s.descendedPullbackIso B f.base).hom
    ((s.pullback f.base).descendedMap m)
    ((s.pullback f.base).descendedTransportIso A e).hom
    ((s.pullback f.base).descendedTransportIso B e).hom
    (((s.pullback f.base).transport e).descendedMap m) hp hv
  have h₂ := compose_squares
    ((Q.map f.base.op.toLoc).toFunctor.map (s.descendedMap m))
    ((s.descendedPullbackIso A f.base).hom ≫
      ((s.pullback f.base).descendedTransportIso A e).hom)
    ((s.descendedPullbackIso B f.base).hom ≫
      ((s.pullback f.base).descendedTransportIso B e).hom)
    (((s.pullback f.base).transport e).descendedMap m)
    (((s.pullback f.base).transport e).changeLifts t A).hom
    (((s.pullback f.base).transport e).changeLifts t B).hom
    (t.descendedMap m) h₁ hc
  simpa only [comparisonAlong, Iso.trans_hom, Category.assoc] using h₂

end StackAtlasLocalLifts

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
    {x : F.obj (.mk (op X))} (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {A : StackAtlasModuleAction F x} {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T)

/-- Descend the original atlas morphism and recover the actual ambient module. -/
def ambientQCMap
    (m : StackAtlasModuleAction.Hom A
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)) :
    s.descendedModule A ⟶ ⟨E.module T,hQC T⟩ :=
  s.descendedMap m ≫ (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom

/-- The underlying ordinary module morphism retains the complete descended source. -/
def ambientMap
    (m : StackAtlasModuleAction.Hom A
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)) :
    (s.descendedModule A).obj ⟶ E.module T :=
  (ObjectProperty.ι _).map (s.ambientQCMap E hQC hCart hCoh hF m)

/-- Each covering member reads the original atlas map followed by its
actual ambient descent comparison. -/
theorem ambientQCMap_local
    (m : StackAtlasModuleAction.Hom A
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x))
    (i : s.cover.I₀) :
    (Q.map (s.cover.f i).op.toLoc).toFunctor.map
        (s.ambientQCMap E hQC hCart hCoh hF m) =
      (s.descendedModuleComparison A).hom.hom i ≫
        (Q.map (s.leg i).op.toLoc).toFunctor.map m.hom ≫
          (E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i := by
  exact ambient_chart_composite (Q.map (s.cover.f i).op.toLoc).toFunctor
    (s.descendedMap m) (E.atlasQuasiCoherentModuleIso hQC hCart hCoh hF x s).hom
    ((s.descendedModuleComparison A).hom.hom i)
    ((s.descendedModuleComparison
      (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)).hom.hom i)
    ((Q.map (s.leg i).op.toLoc).toFunctor.map m.hom)
    ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i)
    (s.descendedMap_local m i)
    (E.atlasQuasiCoherentModuleIso_local hQC hCart hCoh hF x s i)

end StackAtlasLocalLifts
namespace AtlasAmbientRecovery
variable {F : StackGeometry.SchemePF.{u}} (E : ModuleOnStackData F)

/-- Original mixed-test comparisons intertwine the actual structural arrow. -/
theorem crossHom_structural_triangle (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X : Scheme.{u}} (x : F.obj (.mk (op X)))
    {T T' : CoGrothendieck F} (f : T' ⟶ T) [IsIso f.fiber] {Y : Scheme.{u}}
    (q : Y ⟶ T'.base) (r₁ r₀ : Y ⟶ X)
    (β₁ : (F.map r₁.op.toLoc).toFunctor.obj x ≅
      (F.map (q ≫ f.base).op.toLoc).toFunctor.obj T.fiber)
    (β₀ : (F.map r₀.op.toLoc).toFunctor.obj x ≅
      (F.map q.op.toLoc).toFunctor.obj T'.fiber) :
    crossHom E hCart hCoh x x r₁ r₀
        (β₁ ≪≫ (stackPullFiberIso f q (q ≫ f.base) rfl).symm ≪≫ β₀.symm).hom ≫
      crossHom E hCart hCoh x T'.fiber r₀ q β₀.hom =
    crossHom E hCart hCoh x T.fiber r₁ (q ≫ f.base) β₁.hom ≫
      (R.mapComp' f.base.op.toLoc q.op.toLoc (q ≫ f.base).op.toLoc).hom.toNatTrans.app
        (E.module T) ≫ (R.map q.op.toLoc).toFunctor.map (E.transition f) := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [crossHom_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← crossHom_comp E hCart hCoh x T.fiber T'.fiber r₁ (q ≫ f.base) q
    β₁.hom (stackPullFiberIso f q (q ≫ f.base) rfl).inv,
    crossHom_structural_inv E hCart hCoh f q]

end AtlasAmbientRecovery

end SHIGURE.SchemeDescent
