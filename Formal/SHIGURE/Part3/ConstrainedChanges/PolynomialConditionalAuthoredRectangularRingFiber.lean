import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAuthoredRectangularAffineLocus

/-! # Actual ring points over the very same full carrier isomorphism -/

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

/-- A point of the authored rectangular coordinate ring lies over this
specific full carrier isomorphism exactly when its polynomial tuple meets
the written equations and units. The converse uses the real chart inverse. -/
theorem authoredRectangularAffineRingPoint_exists_over (α : M ≅ N) :
    (∃ x, ((authoredRectangularAffineRingPointEquiv source target forward reverse coeff p equations units) x).val =
      α) ↔
    (fun j => endpointPolynomialProbeValue α forward reverse coeff (p j)) ∈
      PolynomialEvaluationChart.valueLocus equations units Γ(X, ⊤) := by
  let point := authoredRectangularAffineRingPointEquiv source target forward reverse coeff p equations units
  constructor
  · rintro ⟨x, same⟩
    exact same ▸ (point x).property
  · intro h
    let original : {a : M ≅ N // (fun j => endpointPolynomialProbeValue a forward reverse coeff (p j)) ∈
        PolynomialEvaluationChart.valueLocus equations units Γ(X, ⊤)} := ⟨α, h⟩
    exact ⟨point.symm original, congrArg Subtype.val (point.apply_symm_apply original)⟩

end SHIGURE.PolynomialRealizations
