import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidRawComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualRelationLocalComparisons

/-! # Actual original relation-cover source equivariance -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open StackGeometry ResidualPieceSources ResidualGroupoidGeometry
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The constructed original full-source comparison on the actual relation
cover preserves the actual ambient action, before global gluing. -/
theorem localSourceIso_equivariant (i : atlas.cover.I₀ × atlas.cover.I₀) :
    let E := residualAmbientFamily P valid atlas hA
    let qc : E.IsQuasiCoherent := (residualAmbientFamily_properties P valid atlas hA).1
    let cart : E.IsCartesian := (residualAmbientFamily_properties P valid atlas hA).2.1
    let coh : E.IsCoherent := (residualAmbientFamily_properties P valid atlas hA).2.2
    let R := representation P atlas hA
    let A := StackAtlasModuleAction.ofModuleOnStackData E qc cart coh hA.2.1 atlas.point
    let m := commonAtlasResidualMap P valid atlas hA
    let Q := quasiCoherentModulesPseudofunctor
    let w := (relationCover P atlas hA).f i
    (localSourceIso P valid atlas hA i).hom ≫
        (Q.map w.op.toLoc).toFunctor.map ((Q.map (AtlasGroupoid.target R).op.toLoc).toFunctor.map m) =
      (Q.map w.op.toLoc).toFunctor.map ((Q.map (AtlasGroupoid.source R).op.toLoc).toFunctor.map m) ≫
        (Q.map w.op.toLoc).toFunctor.map
          (A.hom (AtlasGroupoid.source R) (AtlasGroupoid.target R) (AtlasGroupoid.universalIso R).hom) := by
  let E := residualAmbientFamily P valid atlas hA
  let qc : E.IsQuasiCoherent := (residualAmbientFamily_properties P valid atlas hA).1
  let cart : E.IsCartesian := (residualAmbientFamily_properties P valid atlas hA).2.1
  let coh : E.IsCoherent := (residualAmbientFamily_properties P valid atlas hA).2.2
  let R := representation P atlas hA
  let s := AtlasGroupoid.source R
  let t := AtlasGroupoid.target R
  let w := (relationCover P atlas hA).f i
  let l := ResidualRelationCover.leftLeg atlas.cover s t i
  let r := ResidualRelationCover.rightLeg atlas.cover s t i
  let hl := ResidualRelationCover.leftLeg_fac atlas.cover s t i
  let hr := ResidualRelationCover.rightLeg_fac atlas.cover s t i
  let M := commonAtlasResidualModule P valid atlas hA
  let Mi := commonPieceSource P valid atlas hA i.1
  let Mj := commonPieceSource P valid atlas hA i.2
  let ei := commonAtlasResidualChartIso P valid atlas hA i.1
  let ej := commonAtlasResidualChartIso P valid atlas hA i.2
  let m := commonAtlasResidualMap P valid atlas hA
  let ni := commonPieceAmbientMap P valid atlas hA i.1
  let nj := commonPieceAmbientMap P valid atlas hA i.2
  have hi := commonAtlasResidualChartIso_inclusion P valid atlas hA i.1
  have hj := commonAtlasResidualChartIso_inclusion P valid atlas hA i.2
  let θ := relationChartIso P valid atlas hA i
  have compatible := ResidualRelationLocalComparisons.comparisonIso_inclusion E qc cart coh hA.2.1 atlas.point
    s t (AtlasGroupoid.universalIso R) w (atlas.cover.f i.1) (atlas.cover.f i.2) l r hl hr
    M Mi Mj ei ej m ni nj hi hj θ (relationChartIso_raw_square P valid atlas hA i)
  exact compatible

end SHIGURE.StackQuantities.ResidualGroupoidSources
