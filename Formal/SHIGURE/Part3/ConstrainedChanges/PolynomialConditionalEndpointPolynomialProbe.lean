import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointFramedProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialExternalEndpointEvaluation

/-! # Polynomial values in both directions of the same endpoint isomorphism -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

variable {X Y : Scheme.{u}} {M N M' N' : X.Modules} {m n : ℕ}
  {I J k : Type u} [CommRing k]

/-- Read both directions of the original isomorphism on intrinsic probes,
using the existing pointwise endpoint probe evaluation. -/
def endpointScalarProbeValues (α : M ≅ N)
    (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M) :
    I ⊕ J → Γ(X, ⊤) :=
  endpointProbeValues (α.homToEquiv (Z := unitModule X))
    (fun i => ((forward i).seed, fun x => (x ≫ (forward i).readout).val.app (op ⊤) (1 : Γ(X, ⊤))))
    (fun j => ((reverse j).seed, fun x => (x ≫ (reverse j).readout).val.app (op ⊤) (1 : Γ(X, ⊤))))

/-- Forward probe variables read the actual forward arrow. -/
theorem endpointScalarProbeValues_forward (α : M ≅ N)
    (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M) (i : I) :
    endpointScalarProbeValues α forward reverse (.inl i) = (forward i).value α.hom := by
  exact congrArg (fun h => h.val.app (op ⊤) (1 : Γ(X, ⊤)))
    (Category.assoc (forward i).seed α.hom (forward i).readout)

/-- Reverse probe variables read the actual inverse arrow. -/
theorem endpointScalarProbeValues_reverse (α : M ≅ N)
    (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M) (j : J) :
    endpointScalarProbeValues α forward reverse (.inr j) = (reverse j).value α.inv := by
  exact congrArg (fun h => h.val.app (op ⊤) (1 : Γ(X, ⊤)))
    (Category.assoc (reverse j).seed α.inv (reverse j).readout)

variable (α : M ≅ N) (forward : I → EndpointScalarProbe M N) (reverse : J → EndpointScalarProbe N M)
  (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (I ⊕ J) k)

/-- Evaluate the same prescribed polynomial at its actual coefficient map
and its original forward and inverse scalar probes. -/
def endpointPolynomialProbeValue : Γ(X, ⊤) :=
  MvPolynomial.eval₂ coeff (endpointScalarProbeValues α forward reverse) p

/-- Pullback respects the full polynomial in the original probes and coefficients. -/
theorem endpointPolynomialProbeValue_pullback (f : Y ⟶ X) :
    endpointPolynomialProbeValue ((Scheme.Modules.pullback f).mapIso α)
      (fun i => (forward i).pullback f) (fun j => (reverse j).pullback f) (f.appTop.hom.comp coeff) p =
      f.appTop (endpointPolynomialProbeValue α forward reverse coeff p) := by
  unfold endpointPolynomialProbeValue
  rw [MvPolynomial.eval₂_comp_left f.appTop.hom]
  congr 1
  funext slot
  cases slot with
  | inl i =>
    rw [endpointScalarProbeValues_forward]
    change ((forward i).pullback f).value ((Scheme.Modules.pullback f).map α.hom) =
      f.appTop (endpointScalarProbeValues α forward reverse (.inl i))
    rw [endpointScalarProbeValues_forward]
    exact (forward i).value_pullback f α.hom
  | inr j =>
    rw [endpointScalarProbeValues_reverse]
    change ((reverse j).pullback f).value ((Scheme.Modules.pullback f).map α.inv) =
      f.appTop (endpointScalarProbeValues α forward reverse (.inr j))
    rw [endpointScalarProbeValues_reverse]
    exact (reverse j).value_pullback f α.inv

/-- Changing the carrier identifications transports both probes before
evaluating the same polynomial. -/
theorem endpointPolynomialProbeValue_transport (source : M ≅ M') (target : N ≅ N') :
    endpointPolynomialProbeValue (source.symm ≪≫ α ≪≫ target)
      (fun i => (forward i).transport source target) (fun j => (reverse j).transport target source) coeff p =
      endpointPolynomialProbeValue α forward reverse coeff p := by
  unfold endpointPolynomialProbeValue
  congr 1
  funext slot
  cases slot with
  | inl i =>
    rw [endpointScalarProbeValues_forward, endpointScalarProbeValues_forward]
    exact (forward i).value_transport source target α.hom
  | inr j =>
    rw [endpointScalarProbeValues_reverse, endpointScalarProbeValues_reverse]
    simpa only [Iso.trans_inv, Iso.symm_inv, Category.assoc] using
      (reverse j).value_transport target source α.inv

variable (source : Marked.freeModuleSheaf X m ≅ M) (target : Marked.freeModuleSheaf X n ≅ N)

/-- Use the actual two rectangular chart matrices on the transported seeds,
evaluating the result with the same intrinsic linear functionals. -/
def framedEndpointPolynomialProbeValue : Γ(X, ⊤) :=
  MvPolynomial.eval₂ coeff
    (Sum.elim (fun i => (forward i).framedValue source target α.hom)
      (fun j => (reverse j).framedValue target source α.inv)) p

/-- Evaluating the two chart matrices computes the original polynomial value. -/
theorem framedEndpointPolynomialProbeValue_eq_value :
    framedEndpointPolynomialProbeValue α forward reverse coeff p source target =
      endpointPolynomialProbeValue α forward reverse coeff p := by
  unfold framedEndpointPolynomialProbeValue endpointPolynomialProbeValue
  congr 1
  funext slot
  cases slot with
  | inl i =>
    rw [endpointScalarProbeValues_forward]
    exact (forward i).framedValue_eq_value source target α.hom
  | inr j =>
    rw [endpointScalarProbeValues_reverse]
    exact (reverse j).framedValue_eq_value target source α.inv

end SHIGURE.PolynomialRealizations
