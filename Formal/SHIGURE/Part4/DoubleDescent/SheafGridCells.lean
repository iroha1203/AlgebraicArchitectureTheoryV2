import Formal.SHIGURE.Part4.DoubleDescent.SheafGridCoeff
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDecl
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders

/-! # Matching the two restrictions in the sheaf case of Theorem 10.6

## Implementation notes

Both restrictions act on the same local structures and maps. For their
transitions use the two comparison squares, one in the category of
coefficient transitions and one on the declaration data at each open.
This only compares restrictions of a given global model and therefore
does not assume that the two reconstructions agree.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Both orders restrict to the same sheaves and structure maps at each cell. -/
def cellsIso :
    (coeffStage C K).restrict ⋙ (grid C K).localFamily (horizontal C K) (vertical C K) ≅
      Transition.Grid.other (declStage C K) ⋙
        (grid C K).localFamily (horizontal C K) (vertical C K) :=
  NatIso.ofComponents (fun A => Pi.isoMk fun i => Pi.isoMk fun a =>
    (restrictDeclarations_changeIso (C.f a) (inclusion (K.subset i))).app A)
    (by
      intro A B g
      funext i a
      exact (restrictDeclarations_changeIso (C.f a) (inclusion (K.subset i))).hom.naturality g)

end SHIGURE.SheafGrid
