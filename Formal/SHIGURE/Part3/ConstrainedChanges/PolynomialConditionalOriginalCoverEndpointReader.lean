import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointNormalization

/-! # Read a global endpoint on each original fppf member -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U)

local notation "A" => polynomialDescendedModel E rank d cover D

/-- Read the whole endpoint on an original member using the actual inverse
source counit and pullback of the independently prescribed target. -/
def originalCoverEndpoint (c : SheafPolynomialEndpointIso a A F) (r : cover.I₀) :
    SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)) :=
  conjugateFixedEndpointSource (polynomialDescendedLocalModelIso E rank d cover D r).symm
    (c.pullback (cover.f r))

/-- Normalizing the actual original-cover reader gives the original
pulled global endpoint, with the entire carrier isomorphisms and graphs. -/
theorem originalCoverEndpoint_normalizes (c : SheafPolynomialEndpointIso a A F) (r : cover.I₀) :
    polynomialNormalizedFixedEndpoint E rank d cover D F a
      (originalCoverEndpoint E rank d cover D F a c) r = c.pullback (cover.f r) := by
  unfold polynomialNormalizedFixedEndpoint originalCoverEndpoint
  simpa only [Iso.symm_symm_eq] using
    conjugateFixedEndpointSource_inverse (polynomialDescendedLocalModelIso E rank d cover D r).symm
      (c.pullback (cover.f r))

/-- The descended endpoint reads the literal original local isomorphism. -/
theorem originalCoverEndpoint_eq_of_normalizedRecovery
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (c : SheafPolynomialEndpointIso a A F)
    (recovery : ∀ r, c.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a L r)
    (r : cover.I₀) :
    originalCoverEndpoint E rank d cover D F a c r = L r := by
  simpa only [originalCoverEndpoint, conjugateFixedEndpointSource, Iso.refl_symm] using
    polynomialFixedEndpoint_recovers E rank d cover D F a L c recovery r

end SHIGURE.PolynomialRealizations
