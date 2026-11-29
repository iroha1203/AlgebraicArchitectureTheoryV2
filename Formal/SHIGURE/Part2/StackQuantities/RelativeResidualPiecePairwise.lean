import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceDescent
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPairwiseConstructor

/-! # Original residual pairwise source datum

Unit and cocycle are consequences of the constructed embeddings. The
constructor is proved before specializing its objects to the original ideals.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe t u v a b

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original embeddings remain monic on the actual middle-triple
projection because that projection is a flat morphism of schemes. -/
theorem commonPieceAmbientMap_triple_mono (i j l : atlas.cover.I₀) :
    Mono ((quasiCoherentModulesPseudofunctor.map
      (pairwiseTripleLast atlas.cover.f i j l).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA l)) := by
  letI : Flat (atlas.cover.f i) := (atlas.cover.map_prop i).1
  letI : Flat (atlas.cover.f j) := (atlas.cover.map_prop j).1
  letI : Flat (atlas.cover.f l) := (atlas.cover.map_prop l).1
  have flat : Flat (pairwiseTripleLast atlas.cover.f i j l) := by
    dsimp only [pairwiseTripleLast]
    infer_instance
  exact commonPieceAmbientMap_flat_mono P valid atlas hA l _ flat

/-- The actual original overlap isomorphisms provide a pairwise residual
source datum; its unit and cocycle are derived from monic embeddings. -/
def commonResidualPairwiseData : FppfPairwiseModuleDescentData atlas.cover :=
  pairwiseDescentDataOfMonicEmbedding (commonPieceSource P valid atlas hA)
    (commonOverlapSourceQCIso P valid atlas hA)
    (commonAmbientDescentData P valid atlas hA)
    (commonPieceAmbientMap P valid atlas hA)
    (commonOverlapAmbient_comm P valid atlas hA)
    (fun i => commonPieceAmbientMap_mono P valid atlas hA i)
    (commonPieceAmbientMap_triple_mono P valid atlas hA)

/-- The constructed datum retains each original component module. -/
@[simp] theorem commonResidualPairwiseData_obj (i : atlas.cover.I₀) :
    (commonResidualPairwiseData P valid atlas hA).obj i = commonPieceSource P valid atlas hA i := rfl

/-- The constructed datum retains the actual original overlap isomorphism. -/
@[simp] theorem commonResidualPairwiseData_overlap (i j : atlas.cover.I₀) :
    (commonResidualPairwiseData P valid atlas hA).overlap i j =
      commonOverlapSourceQCIso P valid atlas hA i j := rfl

end SHIGURE.StackQuantities.ResidualPieceSources
