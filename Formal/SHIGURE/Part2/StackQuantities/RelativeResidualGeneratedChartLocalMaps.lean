import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartImages
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAtlasSource
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleAmbientMaps
import Formal.SHIGURE.Part2.Schemes.FppfLocalModuleMorphisms

/-! # Original covering lifts for generated residual chart images

The actual test cover is refined by the original common atlas cover.
Mixed structural comparisons are read through the original Cartesian
ambient module, before any generated source is substituted.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open StackModuleAtlasActionConstruction AtlasAmbientRecovery
universe u
/-- The actual quasi-coherent module pseudofunctor. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}
/-- The actual native module pseudofunctor. -/
private abbrev R : StackGeometry.SchemePF.{u} :=
  Scheme.Modules.pseudofunctor.comp CategoryTheory.Bicategory.Adj.forget₁

/-- An original structural transition is determined by its actual vertical
factor and canonical lift, with both fiber objects specified explicitly. -/
private theorem original_transition_inverse {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X Y : Scheme.{u}} (x : F.obj (.mk (op X))) (y : F.obj (.mk (op Y)))
    (b : Y ⟶ X) (α : y ⟶ (F.map b.op.toLoc).toFunctor.obj x) :
    letI := hCart (⟨b,α⟩ : (⟨Y,y⟩ : CoGrothendieck F) ⟶ ⟨X,x⟩)
    letI := hCart (CoGrothendieck.cartesianLift x b)
    inv (E.transition (⟨b,α⟩ : (⟨Y,y⟩ : CoGrothendieck F) ⟶ ⟨X,x⟩)) =
      fiberMap E hCart hCoh (s := y) (t := (F.map b.op.toLoc).toFunctor.obj x) α ≫
        inv (E.transition (CoGrothendieck.cartesianLift x b)) := by
  let f : (⟨Y,y⟩ : CoGrothendieck F) ⟶ ⟨X,x⟩ := ⟨b,α⟩
  letI := hCart f
  letI := hCart (CoGrothendieck.cartesianLift x b)
  let K := totalModuleFunctor E hCart hCoh
  let v := fiberMap E hCart hCoh (s := y) (t := (F.map b.op.toLoc).toFunctor.obj x) α
  have hk := congrArg K.map (vertical_cartesianLift F b x α)
  rw [CategoryTheory.Functor.map_comp, ← fiberMap_total E hCart hCoh (s := y)
    (t := (F.map b.op.toLoc).toFunctor.obj x) α] at hk
  have h : K.map f =
      (⟨b, v ≫ inv (E.transition (CoGrothendieck.cartesianLift x b))⟩ :
        (⟨Y,E.module ⟨Y,y⟩⟩ : CoGrothendieck R) ⟶ ⟨X,E.module ⟨X,x⟩⟩) := by
    calc
      K.map f = (CoGrothendieck.ι R Y).map v ≫
          K.map (CoGrothendieck.cartesianLift x b) := hk.symm
      _ = _ := by
        change (CoGrothendieck.ι R Y).map v ≫
          (⟨b, inv (E.transition (CoGrothendieck.cartesianLift x b))⟩ :
            (⟨Y,E.module (CoGrothendieck.domainCartesianLift x b)⟩ :
              CoGrothendieck R) ⟶ ⟨X,E.module ⟨X,x⟩⟩) = _
        rw [← vertical_cartesianLift R b (E.module ⟨X,x⟩)
          (inv (E.transition (CoGrothendieck.cartesianLift x b))),
          ← Category.assoc, ← CategoryTheory.Functor.map_comp, vertical_cartesianLift]
  simpa only [eqToHom_refl, Category.comp_id] using CoGrothendieck.Hom.congr h

/-- Mixed atlas-to-test comparison followed by its actual structural
transition recovers the original canonical atlas transition. -/
theorem originalAmbientCrossHom_transition {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    {X₁ X₂ Y : Scheme.{u}} (x₁ : F.obj (.mk (op X₁)))
    (x₂ : F.obj (.mk (op X₂))) (a : Y ⟶ X₁) (b : Y ⟶ X₂)
    (α : (F.map a.op.toLoc).toFunctor.obj x₁ ≅ (F.map b.op.toLoc).toFunctor.obj x₂) :
    crossHom E hCart hCoh x₁ x₂ a b α.hom ≫
      E.transition (⟨b,α.hom⟩ : CoGrothendieck.domainCartesianLift x₁ a ⟶ ⟨X₂,x₂⟩) =
    E.transition (CoGrothendieck.cartesianLift x₁ a) := by
  let f : CoGrothendieck.domainCartesianLift x₁ a ⟶ (⟨X₂,x₂⟩ : CoGrothendieck F) :=
    ⟨b,α.hom⟩
  letI := hCart f
  letI := hCart (CoGrothendieck.cartesianLift x₂ b)
  change (E.transition (CoGrothendieck.cartesianLift x₁ a) ≫
      fiberMap E hCart hCoh (s := (F.map a.op.toLoc).toFunctor.obj x₁)
        (t := (F.map b.op.toLoc).toFunctor.obj x₂) α.hom ≫
        inv (E.transition (CoGrothendieck.cartesianLift x₂ b))) ≫ E.transition f = _
  rw [Category.assoc, ← original_transition_inverse E hCart hCoh x₂
    ((F.map a.op.toLoc).toFunctor.obj x₁) b α.hom,
    IsIso.inv_hom_id, Category.comp_id]

/-- Recovery on a lifting component is the actual mixed structural
comparison of the original ambient module. -/
theorem originalAmbientDescentComponent_crossHom {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hQC : E.IsQuasiCoherent)
    (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F x T) (i : s.cover.I₀) :
    ((E.atlasDescentIso hQC hCart hCoh hF x s).hom.hom i).hom =
      crossHom E hCart hCoh x T.fiber (s.leg i) (s.cover.f i) (s.comparison i).hom := by
  rw [E.atlasDescentIso_hom hQC hCart hCoh hF x s i]
  have hf := fiberMap_inverse E hCart hCoh
    (s := (F.map (s.leg i).op.toLoc).toFunctor.obj x)
    (t := (F.map (s.cover.f i).op.toLoc).toFunctor.obj T.fiber) (s.comparison i).hom
  have hi : inv (s.comparison i).hom = (s.comparison i).inv :=
    IsIso.inv_eq_of_hom_inv_id (s.comparison i).hom_inv_id
  simp only [fiberIso, Iso.trans_inv, Iso.symm_inv, asIso_hom] at hf
  rw [hi] at hf
  dsimp only [crossHom, comparison]
  rw [hf]
  simp only [Category.assoc, asIso_hom, asIso_inv, Iso.app_inv]

/-- Original chart counits preserve an inclusion through any specified
composite atlas map, before actual descended modules are substituted. -/
private theorem original_chart_frame_square {C : Type*} [Category C]
    (G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {X U Y : C} (f : U ⟶ X) (h : Y ⟶ U) (r : Y ⟶ X) (fac : h ≫ f = r)
    (M V : G.obj (.mk (op X))) (N : G.obj (.mk (op U)))
    (e : (G.map f.op.toLoc).toFunctor.obj M ≅ N)
    (m : M ⟶ V) (n : N ⟶ (G.map f.op.toLoc).toFunctor.obj V)
    (compatible : e.hom ≫ n = (G.map f.op.toLoc).toFunctor.map m) :
    (((Cat.Hom.toNatIso (G.mapComp' f.op.toLoc h.op.toLoc r.op.toLoc
        (congrArg (fun a => a.op.toLoc) fac))).app M) ≪≫
      (G.map h.op.toLoc).toFunctor.mapIso e).hom ≫
        (G.map h.op.toLoc).toFunctor.map n =
      (G.map r.op.toLoc).toFunctor.map m ≫
        (G.mapComp' f.op.toLoc h.op.toLoc r.op.toLoc
          (congrArg (fun a => a.op.toLoc) fac)).hom.toNatTrans.app V := by
  let c := Cat.Hom.toNatIso (G.mapComp' f.op.toLoc h.op.toLoc r.op.toLoc
    (congrArg (fun a => a.op.toLoc) fac))
  change (c.hom.app M ≫ (G.map h.op.toLoc).toFunctor.map e.hom) ≫
    (G.map h.op.toLoc).toFunctor.map n = _
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, compatible]
  exact (c.hom.naturality m).symm

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The genuine lifting cover is refined by pulling back the original
common atlas cover along each of its original atlas legs. -/
def generatedChartRefinementCover {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T) : FppfCover.{u,u} T.base :=
  s.cover.bind (fun i => atlas.cover.pullback₁ (s.leg i))

/-- A refined component retains its actual map into an original common
cover component, with no flatness assumption on this atlas leg. -/
def generatedChartRefinementLeg {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T)
    (z : (generatedChartRefinementCover P atlas s).I₀) :
    (generatedChartRefinementCover P atlas s).X z ⟶ atlas.cover.X z.2 :=
  atlas.cover.pullbackHom (s.leg z.1) z.2

/-- The refined cover carries the original structural comparisons and
atlas maps that factor through the original common cover pieces. -/
def generatedChartLocalLifts {T : CoGrothendieck F}
    (s : StackAtlasLocalLifts F atlas.point T) : StackAtlasLocalLifts F atlas.point T where
  cover := generatedChartRefinementCover P atlas s
  leg z := generatedChartRefinementLeg P atlas s z ≫ atlas.cover.f z.2
  comparison z := s.comparisonOnTest
    ((generatedChartRefinementCover P atlas s).f z) z.1
    ((atlas.cover.pullback₁ (s.leg z.1)).f z.2) rfl
    (generatedChartRefinementLeg P atlas s z ≫ atlas.cover.f z.2)
    (atlas.cover.pullbackHom_map (s.leg z.1) z.2).symm

/-- The original atlas counit recovers a full chart source along any
actual atlas map factoring through its original common cover component. -/
def originalAtlasChartTestIso {Y : Scheme.{u}} (r : Y ⟶ atlas.chart)
    (i : atlas.cover.I₀) (h : Y ⟶ atlas.cover.X i) (fac : h ≫ atlas.cover.f i = r) :
    (Q.map r.op.toLoc).toFunctor.obj (commonAtlasResidualModule P valid atlas hA) ≅
      (Q.map h.op.toLoc).toFunctor.obj (commonPieceSource P valid atlas hA i) :=
  ((Cat.Hom.toNatIso (Q.mapComp' (atlas.cover.f i).op.toLoc h.op.toLoc r.op.toLoc
      (congrArg (fun a => a.op.toLoc) fac))).app (commonAtlasResidualModule P valid atlas hA)) ≪≫
    (Q.map h.op.toLoc).toFunctor.mapIso (commonAtlasResidualChartIso P valid atlas hA i)

/-- The recovered original source counit retains its actual map to the
original atlas ambient, with the genuine pullback composition comparison. -/
theorem originalAtlasChartTestIso_inclusion {Y : Scheme.{u}} (r : Y ⟶ atlas.chart)
    (i : atlas.cover.I₀) (h : Y ⟶ atlas.cover.X i) (fac : h ≫ atlas.cover.f i = r) :
    (originalAtlasChartTestIso P valid atlas hA r i h fac).hom ≫
      (Q.map h.op.toLoc).toFunctor.map (commonPieceAmbientMap P valid atlas hA i) =
    (Q.map r.op.toLoc).toFunctor.map (commonAtlasResidualMap P valid atlas hA) ≫
      (Q.mapComp' (atlas.cover.f i).op.toLoc h.op.toLoc r.op.toLoc
        (congrArg (fun a => a.op.toLoc) fac)).hom.toNatTrans.app (ambientOnAtlas P valid atlas hA) :=
  original_chart_frame_square Q (atlas.cover.f i) h r fac
    (commonAtlasResidualModule P valid atlas hA) (ambientOnAtlas P valid atlas hA)
    (commonPieceSource P valid atlas hA i) (commonAtlasResidualChartIso P valid atlas hA i)
    (commonAtlasResidualMap P valid atlas hA) (commonPieceAmbientMap P valid atlas hA i)
    (commonAtlasResidualChartIso_inclusion P valid atlas hA i)

end SHIGURE.StackQuantities.ResidualPieceSources
