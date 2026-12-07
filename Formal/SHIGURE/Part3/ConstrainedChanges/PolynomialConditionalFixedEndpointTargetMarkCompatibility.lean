import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointTargetMark
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMarkInput

/-! # Use the original compatibility with the named target module -/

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

/-- The original compatibility square applies to the very same carrier
and mark, with proof irrelevance for the chosen quasi-coherence proof. -/
theorem polynomialFixedEndpointTargetMarkCompatible
    (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L) (s : sig.SortType) :
    PolynomialFixedMarkCompatible E rank d cover D s
      (polynomialFixedEndpointTargetModule F (a.onSort s))
      (polynomialFixedEndpointTargetModuleQC F (a.onSort s))
      (polynomialFixedEndpointTargetMark E rank d cover D F a L s) := by
  rw [polynomialFixedEndpointTargetMark_eq E rank d cover D F a L s]
  exact @compatible s

end SHIGURE.PolynomialRealizations
