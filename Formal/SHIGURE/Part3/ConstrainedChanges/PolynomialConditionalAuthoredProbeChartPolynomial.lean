import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFramedProbePolynomial
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Substituting intrinsic endpoint probes into authored chart conditions -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {X : Scheme.{u}} {M N : X.Modules} {m n : ℕ}
  {I J k : Type u} {Vars : Type v} [CommRing k]
  (source : Marked.freeModuleSheaf X m ≅ M)
  (target : Marked.freeModuleSheaf X n ≅ N)
  (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M)
  (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (I ⊕ J) k)
  (forwardEntry : Fin n × Fin m → Vars) (reverseEntry : Fin m × Fin n → Vars)

/-- Replace each authored variable by its intrinsic scalar probe in the specified
forward or inverse matrix coordinates. The coefficient map is the original one. -/
def authoredEndpointChartPolynomial : MvPolynomial Vars Γ(X, ⊤) :=
  MvPolynomial.bind₁
    (Sum.elim (fun i => (forward i).framedCoordinatePolynomial source target forwardEntry)
      (fun j => (reverse j).framedCoordinatePolynomial target source reverseEntry))
    (MvPolynomial.map coeff p)

/-- Whenever the entries read the actual original isomorphism in both directions,
the derived coordinate polynomial computes the original authored value. -/
theorem authoredEndpointChartPolynomial_aeval (α : M ≅ N) (values : Vars → Γ(X, ⊤))
    (homEntries : Matrix.of (fun i j => values (forwardEntry (i, j))) =
      freeChartLinearMapMatrixEquiv source target α.hom)
    (invEntries : Matrix.of (fun i j => values (reverseEntry (i, j))) =
      freeChartLinearMapMatrixEquiv target source α.inv) :
    MvPolynomial.aeval values
      (authoredEndpointChartPolynomial source target forward reverse coeff p forwardEntry reverseEntry) =
      endpointPolynomialProbeValue α forward reverse coeff p := by
  let slot : I ⊕ J → MvPolynomial Vars Γ(X, ⊤) :=
    Sum.elim (fun i => (forward i).framedCoordinatePolynomial source target forwardEntry)
      (fun j => (reverse j).framedCoordinatePolynomial target source reverseEntry)
  have slotValue : (fun s => MvPolynomial.aeval values (slot s)) =
      endpointScalarProbeValues α forward reverse := by
    funext s
    cases s with
    | inl i =>
      change MvPolynomial.aeval values
        ((forward i).framedCoordinatePolynomial source target forwardEntry) = _
      rw [EndpointScalarProbe.framedCoordinatePolynomial_aeval, homEntries,
        EndpointScalarProbe.framedMatrixReadout_apply, EndpointScalarProbe.framedValue_eq_value,
        endpointScalarProbeValues_forward]
    | inr j =>
      change MvPolynomial.aeval values
        ((reverse j).framedCoordinatePolynomial target source reverseEntry) = _
      rw [EndpointScalarProbe.framedCoordinatePolynomial_aeval, invEntries,
        EndpointScalarProbe.framedMatrixReadout_apply, EndpointScalarProbe.framedValue_eq_value,
        endpointScalarProbeValues_reverse]
  change MvPolynomial.aeval values (MvPolynomial.bind₁ slot (MvPolynomial.map coeff p)) = _
  rw [MvPolynomial.aeval_bind₁, slotValue]
  change MvPolynomial.eval₂ (RingHom.id Γ(X, ⊤)) (endpointScalarProbeValues α forward reverse)
    (MvPolynomial.map coeff p) = MvPolynomial.eval₂ coeff (endpointScalarProbeValues α forward reverse) p
  rw [MvPolynomial.eval₂_map, RingHom.id_comp]

end SHIGURE.PolynomialRealizations
