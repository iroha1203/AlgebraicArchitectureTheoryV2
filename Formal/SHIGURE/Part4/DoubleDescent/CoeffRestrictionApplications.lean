import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPieces
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionDetect
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionExchange

/-! # Testing polynomial coefficient descent on declaration pieces in Theorem 10.6

## Implementation notes

No covering hypothesis on the coefficient maps is needed for these
tests. The covering hypothesis enters when recovering a global object.
Use arbitrary maps here so the comparisons apply also to the maps
between overlaps.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolySupport CoeffPairs.Nerve
universe t u v a b w
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U) {S : Scheme.{u}} {ι : Type t} {T : ι → Scheme.{u}}
  (f : ∀ i, T i ⟶ S)

/-- In the polynomial case of Theorem 10.6 every diagonal and triple equation
can be tested after restriction to the pieces of the declaration cover. -/
theorem coefficient_tests (A : Raw (diagram r b U) f) :
    valid (diagram r b U) f A ↔
      ∀ i, valid (diagram r b (K.piece i)) f (((pieces r b K i).reduct f).move A) :=
  DiagramRestriction.valid_iff_joint (pieces r b K) f (pieces_faithful r b K) A

/-- Over every cell of Definition 10.4 the comparison on global polynomial
objects retains the linear identification on the original bundle. -/
theorem coefficient_exchange (A : Whole r b S U) (i : K.Index) (a : ι)
    (s : DeclarationContext.Selected.SortName (K.piece i)) :
    (((DiagramRestriction.jointExchange (pieces r b K) f).hom.app A).app i a).onSort s =
      𝟙 ((Scheme.Modules.pullback (f a)).obj
        (A.str.carrier (SheafBridge.includeSort (K.subset i) s))) :=
  exchangeAt_hom (f a) (K.subset i) A s

end SHIGURE.PolyBridge
