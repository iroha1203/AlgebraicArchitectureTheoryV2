import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons

/-! # Read the original local fixed marks from the endpoint isomorphisms -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

/-- The original local isomorphism at a source sort, with its actual
fixed-model pullback as target. -/
abbrev polynomialFixedEndpointLocalMark (s : sig.SortType) :
    ∀ r, (D.obj r).str.carrier s ≅
      (Scheme.Modules.pullback (cover.f r)).obj (F.str.carrier (a.onSort s)) :=
  fun r => (L r).onSort s

end SHIGURE.PolynomialRealizations
