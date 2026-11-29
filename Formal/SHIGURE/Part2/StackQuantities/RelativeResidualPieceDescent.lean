import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceEmbeddings
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceAmbientComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualFlatDescentMono
import Formal.SHIGURE.Part2.Schemes.FppfPairwiseMonoCoherence

/-! # Descent of the original common-cover residual source

Original chart sources and their constructed overlap isomorphisms provide
the source datum. Unit and cocycle are derived from actual ambient embeddings.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceBaseGeometry ResidualPieceAmbientComparisons
universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The ambient descent datum is the actual pullback of the original
atlas symmetric-algebra module on the original common cover. -/
def commonAmbientDescentData : FppfModuleDescentData atlas.cover :=
  (fppfModuleComparison atlas.cover).obj (ambientOnAtlas P valid atlas hA)

/-- The original residual overlap preserves the actual canonical ambient
descent map after its original chart comparisons are normalized. -/
theorem commonOverlapAmbient_comm (i j : atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map (pullback.fst (atlas.cover.f i) (atlas.cover.f j)).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA i) ≫
      (descentOverlapIso (commonAmbientDescentData P valid atlas hA) i j).hom =
    (commonOverlapSourceQCIso P valid atlas hA i j).hom ≫
      (quasiCoherentModulesPseudofunctor.map (pullback.snd (atlas.cover.f i) (atlas.cover.f j)).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA j) := by
  apply ObjectProperty.hom_ext
  let E := residualAmbientFamily P valid atlas hA
  let qc : E.IsQuasiCoherent := (residualAmbientFamily_properties P valid atlas hA).1
  let cart : E.IsCartesian := (residualAmbientFamily_properties P valid atlas hA).2.1
  let coh : E.IsCoherent := (residualAmbientFamily_properties P valid atlas hA).2.2
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let Tj : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f j)
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i))) := cart _
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f j))) := cart _
  let mi := chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i)
  let mj := chartInclusionToAmbient P valid atlas hA Tj (atlas.splitting j) (atlas.lawSplitting j)
  have compatible := ambientOverlap_inclusion_comm E qc cart coh atlas.point atlas.cover i j
    (commonPieceSource P valid atlas hA i).obj (commonPieceSource P valid atlas hA j).obj
    mi mj (commonOverlapSourceIso P valid atlas hA i j).hom
    (commonOverlapSourceIso_ambient P valid atlas hA i j)
  exact compatible.symm

end SHIGURE.StackQuantities.ResidualPieceSources
