import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverDescent

/-! # Effective descent of actual endpoint marks -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies PolynomialRealizations

variable {X : Scheme.{u}} {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (a : Interpretation S T) (cover : FppfCover.{u,v} X)

/-- The independent local endpoint data consists of original
primitive-preserving isomorphisms and their actual overlap squares. -/
abbrev ActualCoverEndpoint (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e) :=
  {L : ∀ j, SheafPolynomialEndpointIso a (A.pullback (cover.f j)) (B.pullback (cover.f j)) //
    EndpointNativeCoverCompatible cover L}

/-- Existing fppf effectivity gives a unique complete original isomorphism
from the compatible local endpoints. -/
theorem actualCoverEndpoint_existsUnique (L : ActualCoverEndpoint a cover A B) :
    ∃! c : SheafPolynomialEndpointIso a A B, ∀ j, c.pullback (cover.f j) = L.val j :=
  endpointNativeCover_existsUnique cover L.val L.property

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
