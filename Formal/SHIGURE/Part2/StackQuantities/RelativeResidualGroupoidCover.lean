import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidGeometry
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualRelationCover
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualRelationArrows

/-! # Original common-cover refinement of the represented atlas relation -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open StackGeometry
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Both actual groupoid legs pull the original splitting cover to a common cover. -/
def relationCover : FppfCover.{u,u} (representation P atlas hA).total :=
  ResidualRelationCover.commonCover atlas.cover
    (AtlasGroupoid.source (representation P atlas hA)) (AtlasGroupoid.target (representation P atlas hA))

/-- The common point is the pullback of the original source structural point. -/
abbrev relationTest (i : atlas.cover.I₀ × atlas.cover.I₀) : CoGrothendieck F :=
  ResidualRelationArrows.commonTest atlas.point (AtlasGroupoid.source (representation P atlas hA))
    ((relationCover P atlas hA).f i)

/-- The first original cover component is reached by its actual structural lift. -/
def relationLeftArrow (i : atlas.cover.I₀ × atlas.cover.I₀) :
    relationTest P atlas hA i ⟶ CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i.1) :=
  ResidualRelationArrows.leftArrow atlas.point (AtlasGroupoid.source (representation P atlas hA))
    ((relationCover P atlas hA).f i) (atlas.cover.f i.1)
    (ResidualRelationCover.leftLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)
    (ResidualRelationCover.leftLeg_fac atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)

/-- The original universal groupoid isomorphism supplies the second structural lift. -/
def relationRightArrow (i : atlas.cover.I₀ × atlas.cover.I₀) :
    relationTest P atlas hA i ⟶ CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i.2) :=
  ResidualRelationArrows.rightArrow atlas.point (AtlasGroupoid.source (representation P atlas hA))
    (AtlasGroupoid.target (representation P atlas hA)) (AtlasGroupoid.universalIso (representation P atlas hA))
    ((relationCover P atlas hA).f i) (atlas.cover.f i.2)
    (ResidualRelationCover.rightLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)
    (ResidualRelationCover.rightLeg_fac atlas.cover (AtlasGroupoid.source (representation P atlas hA))
      (AtlasGroupoid.target (representation P atlas hA)) i)

/-- The actual first structural lift has flat scheme base. -/
instance relationLeftArrow_flat (i : atlas.cover.I₀ × atlas.cover.I₀) :
    Flat (relationLeftArrow P atlas hA i).base := by
  change Flat (ResidualRelationCover.leftLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
    (AtlasGroupoid.target (representation P atlas hA)) i)
  infer_instance

/-- The actual second structural lift has flat scheme base. -/
instance relationRightArrow_flat (i : atlas.cover.I₀ × atlas.cover.I₀) :
    Flat (relationRightArrow P atlas hA i).base := by
  change Flat (ResidualRelationCover.rightLeg atlas.cover (AtlasGroupoid.source (representation P atlas hA))
    (AtlasGroupoid.target (representation P atlas hA)) i)
  infer_instance

end SHIGURE.StackQuantities.ResidualGroupoidGeometry
