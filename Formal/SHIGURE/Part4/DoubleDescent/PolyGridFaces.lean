import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCells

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

/-- The standard identification preserves both families of transitions in (10.1). -/
def faces : Transition.Grid.Faces (coeffStage C r b K) (declStage C r b K) where
  iso := cellsIso C r b K
  horizontal X := by
    funext i a
    exact congrFun (congrFun (((DiagramRestriction.jointExchange (pieces r b K) C.f).hom.app X).comm) i) a
  vertical X := by
    funext z a
    exact congrFun (((baseCompareIso r b K (C.f a)).inv.app X).comm) z

/-- The restriction to the checked double family is an equivalence, including on
all noninvertible structure maps. -/
theorem restrict_equiv : (coeffStage C r b K).restrict.IsEquivalence :=
  (coeffStage C r b K).restrict_isEquivalence

end SHIGURE.PolyGrid
