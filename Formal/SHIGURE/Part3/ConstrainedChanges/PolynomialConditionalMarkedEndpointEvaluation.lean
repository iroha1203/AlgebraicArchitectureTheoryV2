import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRelativeEndpointNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.LocallyFreePolynomialModels

/-! # Evaluation on a fixed endpoint with an independent source marking -/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges

open AlgebraicGeometry CategoryTheory
open PolynomialRealizations

variable {C : Type v} [Groupoid.{w} C] {X : Scheme.{u}} {S : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  (R : C ⥤ LocallyFreePolynomialModels X S) (s : S.signature.SortType) (M : X.Modules)

local notation "K" => LocallyFreePolynomialModels.carrier (X := X) (T := S) s

/-- Keep the independent source carrier mark as part of the original record.
The external endpoint is still the whole native model. -/
abbrev markedSourceEndpoint := markedEndpointReadout R K M

variable (B : LocallyFreePolynomialModels X S)

local notation "Fiber" => EndpointFiber (markedSourceEndpoint R s M) B

/-- Read the actual fixed-endpoint identification against the original
source mark. The inverse uses the inverses of these same isomorphisms. -/
abbrev markedEndpointCarrierIso (x : Fiber) : M ≅ B.str.carrier s :=
  relativeEndpointIso R K M B x

variable {P Q k : Type u} [CommRing k]
  (forward : P → EndpointScalarProbe M (B.str.carrier s))
  (reverse : Q → EndpointScalarProbe (B.str.carrier s) M)
  (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)

/-- The polynomial uses the actual endpoint and its inverse. Comparison
invariance comes from the original source mark and the endpoint equations. -/
abbrev markedEndpointProbeEvaluation : Fiber ⥤ Discrete Γ(X, ⊤) :=
  relativeEndpointEvaluation R K M B (fun h => endpointPolynomialProbeValue h forward reverse coeff p)

end SHIGURE.ConstrainedChanges
