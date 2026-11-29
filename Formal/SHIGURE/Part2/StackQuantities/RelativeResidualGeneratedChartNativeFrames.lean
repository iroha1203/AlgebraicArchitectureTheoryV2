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

/-- Native projection preserves composition of actual QC morphisms. -/
private theorem qc_comp_hom {X : Scheme.{u}} {M N K : Q.obj (.mk (op X))}
    (f : M ⟶ N) (g : N ⟶ K) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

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
  have hs := congrArg (fun a => a.hom)
    (originalAtlasChartTestIso_inclusion P valid atlas hA r i h fac)
  simp only [qc_comp_hom, qc_map_hom] at hs
  have hc := quasiCoherentMapComp'_hom h (atlas.cover.f i) r fac
    (ambientOnAtlas P valid atlas hA)
  change ((Q.mapComp' (atlas.cover.f i).op.toLoc h.op.toLoc r.op.toLoc
    (congrArg (fun a => a.op.toLoc) fac)).hom.toNatTrans.app (ambientOnAtlas P valid atlas hA)).hom = _ at hc
  rw [hc] at hs
  simpa only [Category.assoc] using hs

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
  have ht := original_transition_composite E (residualAmbientFamily_properties P valid atlas hA).2.2
    gi fi (CoGrothendieck.cartesianLift atlas.point r)
    (originalChartPieceArrow_atlas atlas.point (atlas.cover.f i) h r fac)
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
