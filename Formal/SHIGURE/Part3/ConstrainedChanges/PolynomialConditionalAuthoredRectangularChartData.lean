import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRectangularCarrierAffineChart

/-! # The authored coordinate polynomials on the actual rectangular carrier chart -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies
open SHIGURE.ConstrainedChanges

variable {X : Scheme.{u}} {M N : X.Modules} {m n q r s : ℕ}
  (source : Marked.freeModuleSheaf X m ≅ M) (target : Marked.freeModuleSheaf X n ≅ N)
  {I J k : Type u} [CommRing k]
  (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M)
  (coeff : k →+* Γ(X, ⊤)) (p : Fin q → MvPolynomial (I ⊕ J) k)
  (equations : Fin r → MvPolynomial (Fin q) Γ(X, ⊤))
  (units : Fin s → MvPolynomial (Fin q) Γ(X, ⊤))

/-- Use global sections as coefficients for the two rectangular matrices underlying the affine probe
chart of Corollary 8.9. -/
private abbrev Base (X : Scheme.{u}) (m n : ℕ) := rectangularCarrierChart (R := Γ(X, ⊤)) m n

/-- Read an authored observable in the actual rectangular chart coordinates. -/
noncomputable def rectangularCarrierProbePolynomial (j : Fin q) : MvPolynomial (Fin (Base X m n).coordinateCount) Γ(X, ⊤) :=
  MvPolynomial.rename (rectangularCarrierChartEnumeration m n)
    (authoredEndpointChartPolynomial source target forward reverse coeff (p j) Sum.inl Sum.inr)

/-- The same two rectangular inverse equations with the author's finite equalities and unit
conditions imposed through the two original arrow matrices. -/
noncomputable def authoredRectangularAffineChart : PolynomialEvaluationChart Γ(X, ⊤) :=
  PolynomialEvaluationChart.pullback (Base X m n).equation
    (rectangularCarrierProbePolynomial source target forward reverse coeff p) equations units

/-- The actual base-chart point evaluates the same original full endpoint. -/
theorem rectangularCarrierProbePolynomial_value (x : (Base X m n).Point (R := Γ(X, ⊤))) (j : Fin q) :
    MvPolynomial.aeval x.val (rectangularCarrierProbePolynomial source target forward reverse coeff p j) =
      endpointPolynomialProbeValue (rectangularCarrierChartPointEquiv source target x) forward reverse coeff (p j) := by
  let poly : MvPolynomial (EndpointProbeChartSlots m n) Γ(X, ⊤) :=
    authoredEndpointChartPolynomial source target forward reverse coeff (p j) Sum.inl Sum.inr
  let point := rectangularCarrierChartPointEquiv source target x
  have entries := rectangularCarrierChartPointEquiv_coordinates source target x
  calc
    _ = MvPolynomial.aeval (x.val ∘ rectangularCarrierChartEnumeration m n) poly :=
      MvPolynomial.aeval_rename _ _ _
    _ = MvPolynomial.aeval (endpointProbeChartCoordinates source target point) poly :=
      (congrArg (fun z : EndpointProbeChartSlots m n → Γ(X, ⊤) => MvPolynomial.aeval z poly) entries).symm
    _ = _ := authoredEndpointChartPolynomial_aeval_originalEntries source target point forward reverse coeff (p j)

end SHIGURE.PolynomialRealizations
