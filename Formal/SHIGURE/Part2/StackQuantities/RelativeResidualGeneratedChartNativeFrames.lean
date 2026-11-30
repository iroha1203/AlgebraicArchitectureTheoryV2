import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartLocalMaps
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartFrames

/-! # Native original-atlas counit and ambient transition readings -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
/-- The actual quasi-coherent module pseudofunctor. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The native projection of a genuine QC pullback map. -/
private theorem qc_map_hom {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : Q.obj (.mk (op X))} (m : M ⟶ N) :
    ((Q.map f.op.toLoc).toFunctor.map m).hom = (Scheme.Modules.pullback f).map m.hom := rfl

/-- A functor transports a square to any specified readings of its four arrows. -/
private theorem mapSquare {C D : Type*} [Category C] [Category D] (H : C ⥤ D)
    {A B V W : C} (s : A ⟶ B) (n : B ⟶ W) (u : A ⟶ V) (z : V ⟶ W)
    (square : s ≫ n = u ≫ z)
    (s' : H.obj A ⟶ H.obj B) (n' : H.obj B ⟶ H.obj W)
    (u' : H.obj A ⟶ H.obj V) (z' : H.obj V ⟶ H.obj W)
    (hs : H.map s = s') (hn : H.map n = n') (hu : H.map u = u') (hz : H.map z = z') :
    s' ≫ n' = u' ≫ z' := by
  rw [← hs, ← hn, ← hu, ← hz, ← H.map_comp, ← H.map_comp, square]

/-- A commutative square in the quasi-coherent fibers gives the native square
after inserting the scheme pullback comparison. -/
private theorem nativeChartSquare {X U Y : Scheme.{u}}
    (f : U ⟶ X) (h : Y ⟶ U) (r : Y ⟶ X) (fac : h ≫ f = r)
    (M V : Q.obj (.mk (op X))) (N : Q.obj (.mk (op U)))
    (e : (Q.map r.op.toLoc).toFunctor.obj M ≅ (Q.map h.op.toLoc).toFunctor.obj N)
    (n : N ⟶ (Q.map f.op.toLoc).toFunctor.obj V) (m : M ⟶ V)
    (square : e.hom ≫ (Q.map h.op.toLoc).toFunctor.map n =
      (Q.map r.op.toLoc).toFunctor.map m ≫
        (Q.mapComp' f.op.toLoc h.op.toLoc r.op.toLoc
          (congrArg (fun a => a.op.toLoc) fac)).hom.toNatTrans.app V) :
    e.hom.hom ≫ (Scheme.Modules.pullback h).map n.hom =
      (Scheme.Modules.pullback r).map m.hom ≫
        (Scheme.Modules.pullbackCongr fac.symm).hom.app V.obj ≫
          (Scheme.Modules.pullbackComp h f).inv.app V.obj := by
  subst r
  let r := h ≫ f
  have fac : h ≫ f = r := rfl
  exact mapSquare (quasiCoherentModulesProperty.prop (.mk (op Y))).ι
    e.hom ((Q.map h.op.toLoc).toFunctor.map n) ((Q.map r.op.toLoc).toFunctor.map m)
    ((Q.mapComp' f.op.toLoc h.op.toLoc r.op.toLoc
      (congrArg (fun a => a.op.toLoc) fac)).hom.toNatTrans.app V) square
    e.hom.hom ((Scheme.Modules.pullback h).map n.hom) ((Scheme.Modules.pullback r).map m.hom)
    ((Scheme.Modules.pullbackCongr fac.symm).hom.app V.obj ≫ (Scheme.Modules.pullbackComp h f).inv.app V.obj)
    rfl (qc_map_hom h n) (qc_map_hom r m) (quasiCoherentMapComp'_hom h f r fac V)

/-- Read the composite transition on a chart piece using its given factorization of scheme maps. -/
private theorem chartPiece_transition {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCoh : E.IsCoherent) {X U Y : Scheme.{u}}
    (x : F.obj (.mk (op X))) (f : U ⟶ X) (h : Y ⟶ U) (r : Y ⟶ X) (fac : h ≫ f = r) :
    (Scheme.Modules.pullbackCongr fac.symm).hom.app (E.module ⟨X,x⟩) ≫
      (Scheme.Modules.pullbackComp h f).inv.app (E.module ⟨X,x⟩) ≫
      (Scheme.Modules.pullback h).map (E.transition (CoGrothendieck.cartesianLift x f)) ≫
        E.transition (originalChartPieceArrow x f h r fac) =
      E.transition (CoGrothendieck.cartesianLift x r) := by
  subst r
  exact original_transition_composite E hCoh (originalChartPieceArrow x f h (h ≫ f) rfl)
    (CoGrothendieck.cartesianLift x f) (CoGrothendieck.cartesianLift x (h ≫ f))
    (originalChartPieceArrow_atlas x f h (h ≫ f) rfl)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Forgetting the original atlas source counit retains its native
inclusion equation and actual scheme pullback constraints. -/
theorem originalAtlasChartTestIso_native_inclusion {Y : Scheme.{u}} (r : Y ⟶ atlas.chart)
    (i : atlas.cover.I₀) (h : Y ⟶ atlas.cover.X i) (fac : h ≫ atlas.cover.f i = r) :
    (originalAtlasChartTestIso P valid atlas hA r i h fac).hom.hom ≫
      (Scheme.Modules.pullback h).map (commonPieceAmbientMap P valid atlas hA i).hom =
    (Scheme.Modules.pullback r).map (commonAtlasResidualMap P valid atlas hA).hom ≫
      (Scheme.Modules.pullbackCongr fac.symm).hom.app (ambientOnAtlas P valid atlas hA).obj ≫
        (Scheme.Modules.pullbackComp h (atlas.cover.f i)).inv.app
          (ambientOnAtlas P valid atlas hA).obj := by
  subst r
  let r := h ≫ atlas.cover.f i
  have fac : h ≫ atlas.cover.f i = r := rfl
  exact nativeChartSquare (atlas.cover.f i) h r fac (commonAtlasResidualModule P valid atlas hA)
    (ambientOnAtlas P valid atlas hA) (commonPieceSource P valid atlas hA i)
    (originalAtlasChartTestIso P valid atlas hA r i h fac)
    (commonPieceAmbientMap P valid atlas hA i) (commonAtlasResidualMap P valid atlas hA)
    (originalAtlasChartTestIso_inclusion P valid atlas hA r i h fac)

/-- The original source counit preserves its full source-to-ambient map
on every factoring atlas leg, including nonflat legs. -/
theorem originalAtlasChartTestIso_ambient {Y : Scheme.{u}} (r : Y ⟶ atlas.chart)
    (i : atlas.cover.I₀) (h : Y ⟶ atlas.cover.X i) (fac : h ≫ atlas.cover.f i = r) :
    (originalAtlasChartTestIso P valid atlas hA r i h fac).hom.hom ≫
      (Scheme.Modules.pullback h).map
        (chartInclusionToAmbient P valid atlas hA
          (CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i))
          (atlas.splitting i) (atlas.lawSplitting i)) ≫
        (residualAmbientFamily P valid atlas hA).transition
          (originalChartPieceArrow atlas.point (atlas.cover.f i) h r fac) =
    (Scheme.Modules.pullback r).map (commonAtlasResidualMap P valid atlas hA).hom ≫
      (residualAmbientFamily P valid atlas hA).transition
        (CoGrothendieck.cartesianLift atlas.point r) := by
  let E := residualAmbientFamily P valid atlas hA
  let Ti := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let fi := CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)
  let gi := originalChartPieceArrow atlas.point (atlas.cover.f i) h r fac
  haveI : IsIso (E.transition fi) := (residualAmbientFamily_properties P valid atlas hA).2.1 fi
  let e := asIso (E.transition fi)
  have hn : (commonPieceAmbientMap P valid atlas hA i).hom ≫ e.hom =
      chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i) := by
    change (chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i) ≫
      e.inv) ≫ e.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs := originalAtlasChartTestIso_native_inclusion P valid atlas hA r i h fac
  have ht := chartPiece_transition E (residualAmbientFamily_properties P valid atlas hA).2.2
    atlas.point (atlas.cover.f i) h r fac
  exact source_frame_ambient (Scheme.Modules.pullback h)
    (originalAtlasChartTestIso P valid atlas hA r i h fac).hom.hom
    (commonPieceAmbientMap P valid atlas hA i).hom
    (chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i)) e
    ((Scheme.Modules.pullback r).map (commonAtlasResidualMap P valid atlas hA).hom)
    ((Scheme.Modules.pullbackCongr fac.symm).hom.app (ambientOnAtlas P valid atlas hA).obj ≫
      (Scheme.Modules.pullbackComp h (atlas.cover.f i)).inv.app (ambientOnAtlas P valid atlas hA).obj)
    (E.transition gi) (E.transition (CoGrothendieck.cartesianLift atlas.point r)) hn
    (by simpa only [Category.assoc] using hs) (by simpa only [Category.assoc] using ht)

end SHIGURE.StackQuantities.ResidualPieceSources
