import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMarkInput
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpointMarks
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentComparison

/-! # Compatibility read from an ordinary descent isomorphism -/

noncomputable section

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor
open Opposite SchemeDescent SemanticChanges

section Compatible

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  {D : FppfPolynomialDescentData (equationTheory E) rank d cover}
  {F : SheafPolynomialModel X (equationTheory E) rank d}
  (m : D ⟶ (fppfPolynomialComparison (equationTheory E) rank d cover).obj F)
  (e : ∀ r, D.obj r ≅ F.pullback (cover.f r))

/-- The ordinary compatible marks are the whole endpoint carrier isomorphisms. -/
theorem polynomialOrdinaryEndpoint_compatible (readout : ∀ r, m.hom r = (e r).hom) :
    PolynomialFixedEndpointCompatible E rank d cover D F (Interpretation.identity (equationTheory E))
      (fun r => polynomialOrdinaryEndpoint (e r)) := by
  intro s
  have same :
      (fun r => (polynomialOrdinaryEndpoint (e r)).onSort s) =
        (fun r => polynomialOrdinaryPulledMark (e r) s) :=
    funext (fun r => polynomialOrdinaryEndpoint_onSort_pulled (e r) s)
  rw [same]
  exact @polynomialOrdinaryEndpointMarks_compatible sig _ _ I E rank d X cover D F m e readout s

end Compatible
end SHIGURE.PolynomialRealizations
