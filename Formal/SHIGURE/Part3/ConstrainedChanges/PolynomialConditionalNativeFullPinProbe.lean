import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalNativeFullPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe

/-! # Read the authored polynomial on a full actual module pin -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory SemanticChanges PolynomialRealizations

/-- A native pin whose actual global section map is an isomorphism. -/
abbrev FullPoints {X : Scheme.{u}} (M : X.Modules)
    (F : TotalCategory (sheafPolynomialDiagramSemantics X)) :=
  {p : Points M F // IsIso p.2}

/-- Value on the forward and inverse arrows of the very same full native pin. -/
noncomputable def fullPinProbeValue {X : Scheme.{u}} {M : X.Modules}
    {F : TotalCategory (sheafPolynomialDiagramSemantics X)} {A B K : Type u} [CommRing K]
    (forward : ∀ s : F.base.obj.signature.SortType, A → EndpointScalarProbe M (F.fiber.str.carrier s))
    (reverse : ∀ s : F.base.obj.signature.SortType, B → EndpointScalarProbe (F.fiber.str.carrier s) M)
    (coeff : K →+* Γ(X, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)
    (p : FullPoints M F) : Γ(X, ⊤) :=
  letI : IsIso p.val.2 := p.property
  endpointPolynomialProbeValue (asIso p.val.2) (forward p.val.1) (reverse p.val.1) coeff polynomial

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
