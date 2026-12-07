import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons

/-! # The actual local carrier isomorphisms are fixed-mark data -/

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

/-- The original local endpoint identifications are compatible when each
of their actual carrier isomorphisms is a mark of the original descent
datum to the corresponding fixed-target carrier. -/
def PolynomialFixedEndpointCompatible : Prop :=
  ∀ s : sig.SortType, PolynomialFixedMarkCompatible E rank d cover D s (F.str.carrier (a.onSort s))
    (F.carrierRank (a.onSort s)).1.quasiCoherent (fun i => (L i).onSort s)

end SHIGURE.PolynomialRealizations
