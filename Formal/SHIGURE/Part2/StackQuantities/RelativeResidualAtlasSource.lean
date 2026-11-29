import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPiecePairwise
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualFlatDescentMono

/-! # The original common-atlas residual module

The original chart sources are descended as full quasi-coherent modules.
Their map is monic after every flat scheme pullback; no image replaces the source.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Pulling the original double-overlap maps constructs the full ordinary
source descent datum, on every cover test and without image replacement. -/
def commonResidualDescentData : FppfModuleDescentData atlas.cover :=
  (commonResidualPairwiseData P valid atlas hA).toDescentData

/-- The actual original component inclusions descend as a morphism to the
canonical ambient datum, with arbitrary-test compatibility derived from pairs. -/
def commonResidualDescentMap : commonResidualDescentData P valid atlas hA ⟶
    commonAmbientDescentData P valid atlas hA :=
  (commonResidualPairwiseData P valid atlas hA).homToDescentData
    (commonAmbientDescentData P valid atlas hA) (commonPieceAmbientMap P valid atlas hA)
    (commonOverlapAmbient_comm P valid atlas hA)

/-- Effective fppf descent of the original common-cover residual modules
constructs the actual source on the original atlas scheme. -/
def commonAtlasResidualModule : quasiCoherentModulesPseudofunctor.obj (.mk (op atlas.chart)) :=
  descendedModuleSource atlas.cover (commonResidualDescentData P valid atlas hA)

/-- The actual source inclusion on the atlas is descended from the original
chart ideal inclusions and their constructed ambient compatibility. -/
def commonAtlasResidualMap : commonAtlasResidualModule P valid atlas hA ⟶ ambientOnAtlas P valid atlas hA :=
  descendedModuleSourceMap atlas.cover (commonResidualDescentData P valid atlas hA)
    (ambientOnAtlas P valid atlas hA) (commonResidualDescentMap P valid atlas hA)

/-- The original native chart inclusions imply categorical monicity of the
actual descended atlas inclusion. -/
instance commonAtlasResidualMap_mono : Mono (commonAtlasResidualMap P valid atlas hA) := by
  exact descendedModuleSourceMap_mono atlas.cover (commonResidualDescentData P valid atlas hA)
    (ambientOnAtlas P valid atlas hA) (commonResidualDescentMap P valid atlas hA) (fun i => by
      change Mono (commonPieceAmbientMap P valid atlas hA i)
      infer_instance)

/-- Every flat scheme pullback of the actual atlas source inclusion is
monic; the original component property is proved from the chart sources. -/
theorem commonAtlasResidualMap_flat_mono {Y : Scheme.{u}} (f : Y ⟶ atlas.chart) (flat : Flat f) :
    Mono ((quasiCoherentModulesPseudofunctor.map f.op.toLoc).toFunctor.map
      (commonAtlasResidualMap P valid atlas hA)) := by
  letI : Flat f := flat
  exact descendedModuleSourceMap_flat_pullback_mono atlas.cover
    (commonResidualDescentData P valid atlas hA) (ambientOnAtlas P valid atlas hA)
    (commonResidualDescentMap P valid atlas hA)
    (fun i {Z} g h => commonPieceAmbientMap_flat_mono P valid atlas hA i g h) f

/-- The atlas source retains the original common-cover modules through
the actual effective-descent counit, including all their transition maps. -/
def commonAtlasResidualComparison :
    (fppfModuleComparison atlas.cover).obj (commonAtlasResidualModule P valid atlas hA) ≅
      commonResidualDescentData P valid atlas hA :=
  descendedModuleSourceComparison atlas.cover (commonResidualDescentData P valid atlas hA)

/-- Reading the actual source comparison on a component recovers that
original residual module, rather than a newly computed image module. -/
def commonAtlasResidualChartIso (i : atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map (atlas.cover.f i).op.toLoc).toFunctor.obj
        (commonAtlasResidualModule P valid atlas hA) ≅ commonPieceSource P valid atlas hA i where
  hom := (commonAtlasResidualComparison P valid atlas hA).hom.hom i
  inv := (commonAtlasResidualComparison P valid atlas hA).inv.hom i
  hom_inv_id := congrArg (fun m => m.hom i) (commonAtlasResidualComparison P valid atlas hA).hom_inv_id
  inv_hom_id := congrArg (fun m => m.hom i) (commonAtlasResidualComparison P valid atlas hA).inv_hom_id

/-- The source comparison preserves the original inclusion on each cover
component, through its original canonical ambient comparison. -/
theorem commonAtlasResidualChartIso_inclusion (i : atlas.cover.I₀) :
    (commonAtlasResidualChartIso P valid atlas hA i).hom ≫ commonPieceAmbientMap P valid atlas hA i =
      (quasiCoherentModulesPseudofunctor.map (atlas.cover.f i).op.toLoc).toFunctor.map
        (commonAtlasResidualMap P valid atlas hA) := by
  have h := congrArg (fun m => m.hom i)
    (map_descendedModuleSourceMap atlas.cover (commonResidualDescentData P valid atlas hA)
      (ambientOnAtlas P valid atlas hA) (commonResidualDescentMap P valid atlas hA))
  exact h.symm

end SHIGURE.StackQuantities.ResidualPieceSources
