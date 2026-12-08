import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAuthoredRectangularChartData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # The authored finite locus of actual framed carrier identifications -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies
open SHIGURE.ConstrainedChanges

/-- Reuse the declared finite equations and units on a base chart with no
unit variables. The original tuple is retained in both directions. -/
private def finiteConditionPointEquiv {R : Type u} [CommRing R] {q r s : ℕ}
    (C : PolynomialEvaluationChart R) (noUnits : C.unitCount = 0)
    (ev : Fin q → MvPolynomial (Fin C.coordinateCount) R)
    (eqs : Fin r → MvPolynomial (Fin q) R) (units : Fin s → MvPolynomial (Fin q) R) :
    (PolynomialEvaluationChart.pullback C.equation ev eqs units).Point (R := R) ≃
      {x : C.Point (R := R) //
        (fun j => MvPolynomial.aeval x.val (ev j)) ∈ PolynomialEvaluationChart.valueLocus eqs units R} where
  toFun x :=
    let h := (PolynomialEvaluationChart.pullback_pointCondition C.equation ev eqs units x.val).mp x.property
    ⟨⟨x.val, ⟨h.1, fun j => Fin.elim0 (Fin.cast noUnits j)⟩⟩, h.2⟩
  invFun x :=
    ⟨x.val.val, (PolynomialEvaluationChart.pullback_pointCondition C.equation ev eqs units x.val.val).mpr
      ⟨x.val.property.1, x.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

variable {X : Scheme.{u}} {M N : X.Modules} {m n q r s : ℕ}
  (source : Marked.freeModuleSheaf X m ≅ M) (target : Marked.freeModuleSheaf X n ≅ N)
  {I J k : Type u} [CommRing k]
  (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M)
  (coeff : k →+* Γ(X, ⊤)) (p : Fin q → MvPolynomial (I ⊕ J) k)
  (equations : Fin r → MvPolynomial (Fin q) Γ(X, ⊤))
  (units : Fin s → MvPolynomial (Fin q) Γ(X, ⊤))

/-- Every solution of the finite authored conditions in the actual framed carrier
chart is exactly one original full identification, and every such identification
has precisely those affine coordinates and unit inverses. -/
noncomputable def authoredRectangularAffinePointEquiv :
    (authoredRectangularAffineChart source target forward reverse coeff p equations units).Point (R := Γ(X, ⊤)) ≃
    {α : M ≅ N // (fun j => endpointPolynomialProbeValue α forward reverse coeff (p j)) ∈
      PolynomialEvaluationChart.valueLocus equations units Γ(X, ⊤)} := by
  let C := rectangularCarrierChart (R := Γ(X, ⊤)) m n
  let ev := rectangularCarrierProbePolynomial source target forward reverse coeff p
  let e := rectangularCarrierChartPointEquiv source target
  have value (x : C.Point (R := Γ(X, ⊤))) :
      (fun j => MvPolynomial.aeval x.val (ev j)) =
        (fun j => endpointPolynomialProbeValue (e x) forward reverse coeff (p j)) :=
    funext (rectangularCarrierProbePolynomial_value source target forward reverse coeff p x)
  exact (finiteConditionPointEquiv C rfl ev equations units).trans
    (e.subtypeEquiv (fun x => by rw [value x]))

/-- The actual ordinary coordinate quotient represents the same finite locus,
using the existing unique inverse-variable representation. -/
noncomputable def authoredRectangularAffineRingPointEquiv :
    ((authoredRectangularAffineChart source target forward reverse coeff p equations units).CoordinateRing
      →ₐ[Γ(X, ⊤)] Γ(X, ⊤)) ≃
    {α : M ≅ N // (fun j => endpointPolynomialProbeValue α forward reverse coeff (p j)) ∈
      PolynomialEvaluationChart.valueLocus equations units Γ(X, ⊤)} :=
  (authoredRectangularAffineChart source target forward reverse coeff p equations units).pointEquiv.trans
    (authoredRectangularAffinePointEquiv source target forward reverse coeff p equations units)

end SHIGURE.PolynomialRealizations
