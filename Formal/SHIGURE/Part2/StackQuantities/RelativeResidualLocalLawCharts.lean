import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartLocalMaps
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartFrames

/-! # Actual locally split Law charts on every test

The original common atlas cover refines the representable test cover.
Each refined component retains its own original named labels and pulls
back its original operations and allowed-input comparison.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualLocalLawCharts
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceSources ResidualTransport
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The representable test cover is refined by the original common splitting cover. -/
def localLifts (T : CoGrothendieck F) : StackAtlasLocalLifts F atlas.point T :=
  generatedChartLocalLifts P atlas
    (stackAtlasLocalLifts_nonempty F atlas.point hA.2.2.1 T).some

/-- The genuine fppf covering family carries the original local Law charts. -/
def localCover (T : CoGrothendieck F) : FppfCover.{u,u} T.base :=
  (localLifts P atlas hA T).cover

/-- The local test point is the original atlas point pulled along its actual leg. -/
def localTest (T : CoGrothendieck F) (z : (localCover P atlas hA T).I₀) : CoGrothendieck F :=
  CoGrothendieck.domainCartesianLift atlas.point ((localLifts P atlas hA T).leg z)

/-- The test comparison uses the original representable-fiber structural isomorphism. -/
def localArrow (T : CoGrothendieck F) (z : (localCover P atlas hA T).I₀) :
    localTest P atlas hA T z ⟶ T :=
  ⟨(localCover P atlas hA T).f z, ((localLifts P atlas hA T).comparison z).hom⟩

/-- The local structural arrow has the actual fppf covering map as its base. -/
theorem localArrow_base (T : CoGrothendieck F) (z : (localCover P atlas hA T).I₀) :
    (localArrow P atlas hA T z).base = (localCover P atlas hA T).f z := rfl

/-- Each refined component maps into its original common atlas component. -/
def pieceArrow (T : CoGrothendieck F) (z : (localCover P atlas hA T).I₀) :
    localTest P atlas hA T z ⟶ CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f z.2) :=
  originalChartPieceArrow atlas.point (atlas.cover.f z.2)
    (generatedChartRefinementLeg P atlas
      (stackAtlasLocalLifts_nonempty F atlas.point hA.2.2.1 T).some z)
    ((localLifts P atlas hA T).leg z) rfl

/-- The pulled splitting keeps this component's original labels. -/
def localChart (T : CoGrothendieck F) (z : (localCover P atlas hA T).I₀) :
    CommonSplittingChart B (localTest P atlas hA T z) :=
  pullbackCommonChart valid.1 (pieceArrow P atlas hA T z) (atlas.splitting z.2)

/-- The pulled Law chart keeps this component's original allowed label tuples. -/
def localLawChart (T : CoGrothendieck F) (z : (localCover P atlas hA T).I₀) :
    CommonLawSplittingChart P (localTest P atlas hA T z) (localChart P valid atlas hA T z) :=
  pullbackCommonLawChart P valid.1 (pieceArrow P atlas hA T z)
    (atlas.splitting z.2) (atlas.lawSplitting z.2)

/-- Operation preservation follows from the original atlas and actual primitive naturality. -/
theorem localChart_preservesOperations (T : CoGrothendieck F)
    (z : (localCover P atlas hA T).I₀) : (localChart P valid atlas hA T z).PreservesOperations :=
  pullbackCommonChart_preservesOperations valid.1 valid.2.2.1
    (pieceArrow P atlas hA T z) (atlas.splitting z.2) (hA.2.2.2.1 z.2)

/-- Allowed-input preservation follows from the original subsheaf comparison. -/
theorem localLawChart_preservesInputs (T : CoGrothendieck F)
    (z : (localCover P atlas hA T).I₀) : (localLawChart P valid atlas hA T z).PreservesInputs :=
  pullbackCommonLawChart_preservesInputs P valid.1 valid.2.2.2.2.2
    (pieceArrow P atlas hA T z) (atlas.splitting z.2) (atlas.lawSplitting z.2) (hA.2.2.2.2 z.2)

end SHIGURE.StackQuantities.ResidualLocalLawCharts
