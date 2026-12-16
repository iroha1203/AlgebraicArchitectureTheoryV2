import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeff
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDecl
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders

/-! # Matching the two restrictions in the polynomial case of Theorem 10.6

## Implementation notes

Both restrictions act on the same local structures and maps. For their
transitions use the two comparison squares, one in the category of
coefficient transitions and one on the declaration data at each coefficient chart.
This only compares restrictions of a given global model and therefore
does not assume that the two reconstructions agree.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- Both orders restrict to the same bundles and linear maps at each cell. -/
def cellsIso :
    (coeffStage C r b K).restrict ⋙ (grid C r b K).localFamily (horizontal C r b K) (vertical C r b K) ≅
      Transition.Grid.other (declStage C r b K) ⋙
        (grid C r b K).localFamily (horizontal C r b K) (vertical C r b K) :=
  NatIso.ofComponents (fun A => Pi.isoMk fun i => Pi.isoMk fun a =>
    (exchange (C.f a) r b (K.subset i)).app A)
    (by
      intro A B g
      funext i a
      exact (exchange (C.f a) r b (K.subset i)).hom.naturality g)

end SHIGURE.PolyGrid
