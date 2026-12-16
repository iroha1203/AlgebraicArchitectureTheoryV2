import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeCoherence

/-! # Restricting the polynomial coefficient diagram of Theorem 10.6 -/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolySupport CoeffPairs.Nerve
universe t u v a b w
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)

/-- The coefficient pseudofunctor before imposing the supported equations. -/
abbrev diagram (U : DeclarationContext P) :=
  sheafPolynomialModelsPseudofunctor (theory U) (fun s => r s.val) (bounds b U)

/-- Declaration restriction with the actual unit and composition isomorphisms. -/
def diagramCut (h : V ≤ U) : DiagramRestriction (diagram r b U) (diagram r b V) where
  cut S := restriction r b S h
  exchange f := exchange f r b h
  unit A := exchangeAt_pullbackId h A
  comp f g A := exchangeAt_pullbackComp f g h A

end SHIGURE.PolyBridge
