import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidCover
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAtlasSource
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualChartPairTransport
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualQCSourceFramePackages

/-! # Full residual source comparisons on the actual atlas relation cover -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open StackGeometry ResidualPieceSources ResidualGroupoidGeometry ResidualChartPairTransport
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Original left chart data constructs its checked source and ambient frame package. -/
def leftFramePackage (i : atlas.cover.I₀ × atlas.cover.I₀) :=
  ResidualQCSourceFramePackages.ofCompatible
    (AtlasGroupoid.source (representation P atlas hA)) ((relationCover P atlas hA).f i)
    (atlas.cover.f i.1)
    (ResidualRelationCover.leftLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)
    (ResidualRelationCover.leftLeg_fac atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)
    (commonAtlasResidualModule P valid atlas hA) (commonPieceSource P valid atlas hA i.1)
    (commonAtlasResidualChartIso P valid atlas hA i.1)
    (ambientOnAtlas P valid atlas hA) (commonAtlasResidualMap P valid atlas hA)
    (commonPieceAmbientMap P valid atlas hA i.1) (commonAtlasResidualChartIso_inclusion P valid atlas hA i.1)

/-- Original right chart data constructs its checked source and ambient frame package. -/
def rightFramePackage (i : atlas.cover.I₀ × atlas.cover.I₀) :=
  ResidualQCSourceFramePackages.ofCompatible
    (AtlasGroupoid.target (representation P atlas hA)) ((relationCover P atlas hA).f i)
    (atlas.cover.f i.2)
    (ResidualRelationCover.rightLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)
    (ResidualRelationCover.rightLeg_fac atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)
    (commonAtlasResidualModule P valid atlas hA) (commonPieceSource P valid atlas hA i.2)
    (commonAtlasResidualChartIso P valid atlas hA i.2)
    (ambientOnAtlas P valid atlas hA) (commonAtlasResidualMap P valid atlas hA)
    (commonPieceAmbientMap P valid atlas hA i.2) (commonAtlasResidualChartIso_inclusion P valid atlas hA i.2)

/-- The actual atlas counit identifies the first full pulled source with its original chart module. -/
def leftSourceFrame (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.obj
        ((quasiCoherentModulesPseudofunctor.map
          (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.obj
            (commonAtlasResidualModule P valid atlas hA)) ≅
      (quasiCoherentModulesPseudofunctor.map
        (ResidualRelationCover.leftLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
          (AtlasGroupoid.target (representation P atlas hA)) i).op.toLoc).toFunctor.obj
        (commonPieceSource P valid atlas hA i.1) :=
  (leftFramePackage P valid atlas hA i).sourceIso

/-- The actual atlas counit identifies the second full pulled source with its original chart module. -/
def rightSourceFrame (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.obj
        ((quasiCoherentModulesPseudofunctor.map
          (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.obj
            (commonAtlasResidualModule P valid atlas hA)) ≅
      (quasiCoherentModulesPseudofunctor.map
        (ResidualRelationCover.rightLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
          (AtlasGroupoid.target (representation P atlas hA)) i).op.toLoc).toFunctor.obj
        (commonPieceSource P valid atlas hA i.2) :=
  (rightFramePackage P valid atlas hA i).sourceIso

/-- Original chart transport and the actual atlas counits compare the two
full sources on each original relation-cover component. -/
def localSourceIso (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.obj
        ((quasiCoherentModulesPseudofunctor.map
          (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.obj
            (commonAtlasResidualModule P valid atlas hA)) ≅
      (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.obj
        ((quasiCoherentModulesPseudofunctor.map
          (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.obj
            (commonAtlasResidualModule P valid atlas hA)) := by
  let gi := relationLeftArrow P atlas hA i
  let gj := relationRightArrow P atlas hA i
  let ci := atlas.splitting i.1
  let cj := atlas.splitting i.2
  let di := atlas.lawSplitting i.1
  let dj := atlas.lawSplitting i.2
  haveI : Flat gi.base := relationLeftArrow_flat P atlas hA i
  haveI : Flat gj.base := relationRightArrow_flat P atlas hA i
  let e := chartPairSourceQCIso P valid atlas hA gi gj ci cj di dj
    (hA.2.2.2.1 i.1) (hA.2.2.2.1 i.2) (hA.2.2.2.2 i.1) (hA.2.2.2.2 i.2)
  exact leftSourceFrame P valid atlas hA i ≪≫ e ≪≫ (rightSourceFrame P valid atlas hA i).symm

/-- The left ambient frame uses the original native module pullback comparisons. -/
def leftAmbientFrame (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.obj
      ((quasiCoherentModulesPseudofunctor.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.obj
        (ambientOnAtlas P valid atlas hA)) ≅
    (quasiCoherentModulesPseudofunctor.map
      (ResidualRelationCover.leftLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
        (AtlasGroupoid.target (representation P atlas hA)) i).op.toLoc).toFunctor.obj
      ((quasiCoherentModulesPseudofunctor.map (atlas.cover.f i.1).op.toLoc).toFunctor.obj
        (ambientOnAtlas P valid atlas hA)) :=
  (leftFramePackage P valid atlas hA i).ambientIso

/-- The left full-source frame preserves its actual original atlas inclusion. -/
theorem leftSourceFrame_inclusion (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (leftSourceFrame P valid atlas hA i).hom ≫
      (quasiCoherentModulesPseudofunctor.map
        (ResidualRelationCover.leftLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
          (AtlasGroupoid.target (representation P atlas hA)) i).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA i.1) =
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.map
      ((quasiCoherentModulesPseudofunctor.map (AtlasGroupoid.source (representation P atlas hA)).op.toLoc).toFunctor.map
        (commonAtlasResidualMap P valid atlas hA)) ≫ (leftAmbientFrame P valid atlas hA i).hom := by
  exact (leftFramePackage P valid atlas hA i).inclusion

/-- The right ambient frame uses the original native module pullback comparisons. -/
def rightAmbientFrame (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.obj
      ((quasiCoherentModulesPseudofunctor.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.obj
        (ambientOnAtlas P valid atlas hA)) ≅
    (quasiCoherentModulesPseudofunctor.map
      (ResidualRelationCover.rightLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
        (AtlasGroupoid.target (representation P atlas hA)) i).op.toLoc).toFunctor.obj
      ((quasiCoherentModulesPseudofunctor.map (atlas.cover.f i.2).op.toLoc).toFunctor.obj
        (ambientOnAtlas P valid atlas hA)) :=
  (rightFramePackage P valid atlas hA i).ambientIso

/-- The right full-source frame preserves its actual original atlas inclusion. -/
theorem rightSourceFrame_inclusion (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (rightSourceFrame P valid atlas hA i).hom ≫
      (quasiCoherentModulesPseudofunctor.map
        (ResidualRelationCover.rightLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
          (AtlasGroupoid.target (representation P atlas hA)) i).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA i.2) =
    (quasiCoherentModulesPseudofunctor.map ((relationCover P atlas hA).f i).op.toLoc).toFunctor.map
      ((quasiCoherentModulesPseudofunctor.map (AtlasGroupoid.target (representation P atlas hA)).op.toLoc).toFunctor.map
        (commonAtlasResidualMap P valid atlas hA)) ≫ (rightAmbientFrame P valid atlas hA i).hom := by
  exact (rightFramePackage P valid atlas hA i).inclusion

end SHIGURE.StackQuantities.ResidualGroupoidSources
