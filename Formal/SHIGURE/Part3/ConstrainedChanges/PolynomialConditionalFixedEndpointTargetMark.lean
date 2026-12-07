import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointLocalMark
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointTargetModule

/-! # Original local mark stated over the named target module -/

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

/-- The original local carrier isomorphism over the prescribed target module. -/
def polynomialFixedEndpointTargetMark (s : sig.SortType) :
    ∀ r, (D.obj r).str.carrier s ≅
      (Scheme.Modules.pullback (cover.f r)).obj (polynomialFixedEndpointTargetModule F (a.onSort s)) :=
  polynomialFixedEndpointLocalMark E rank d cover D F a L s

/-- The named mark reads the complete original local isomorphism. -/
theorem polynomialFixedEndpointTargetMark_eq (s : sig.SortType) :
    polynomialFixedEndpointTargetMark E rank d cover D F a L s =
      (fun r => (L r).onSort s) := rfl

end SHIGURE.PolynomialRealizations
