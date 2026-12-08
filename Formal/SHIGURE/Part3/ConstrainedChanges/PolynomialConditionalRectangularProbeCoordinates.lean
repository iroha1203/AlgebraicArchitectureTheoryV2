import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAuthoredProbeChartPolynomial

/-! # The original rectangular coordinate tuple for an authored endpoint probe -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {X : Scheme.{u}} {M N : X.Modules} {m n : ℕ}
  (source : Marked.freeModuleSheaf X m ≅ M)
  (target : Marked.freeModuleSheaf X n ≅ N)

/-- Index both actual rectangular arrays in the original source and target frames. -/
abbrev EndpointProbeChartSlots (m n : ℕ) := (Fin n × Fin m) ⊕ (Fin m × Fin n)

/-- The true point of the endpoint matrix ambient, using both original arrows. -/
def endpointProbeChartCoordinates (α : M ≅ N) : EndpointProbeChartSlots m n → Γ(X, ⊤) :=
  Sum.elim (fun ij => freeChartLinearMapMatrixEquiv source target α.hom ij.1 ij.2)
    (fun ij => freeChartLinearMapMatrixEquiv target source α.inv ij.1 ij.2)

/-- On the literal rectangular chart of the original isomorphism, the authored
coordinate polynomial equals its intrinsic value with independent ranks. -/
theorem authoredEndpointChartPolynomial_aeval_originalEntries
    {I J k : Type u} [CommRing k] (α : M ≅ N)
    (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M)
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (I ⊕ J) k) :
    MvPolynomial.aeval (endpointProbeChartCoordinates source target α)
      (authoredEndpointChartPolynomial source target forward reverse coeff p Sum.inl Sum.inr) =
      endpointPolynomialProbeValue α forward reverse coeff p :=
  authoredEndpointChartPolynomial_aeval source target forward reverse coeff p Sum.inl Sum.inr
    α (endpointProbeChartCoordinates source target α) rfl rfl

end SHIGURE.PolynomialRealizations
