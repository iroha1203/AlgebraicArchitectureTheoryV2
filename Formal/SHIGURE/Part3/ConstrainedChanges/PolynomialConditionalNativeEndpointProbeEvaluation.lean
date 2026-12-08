import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons

/-! # Polynomial probes on the actual native endpoint over any test scheme -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent SemanticChanges

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X S m d} {F : SheafPolynomialModel X T n e}
  {a : Interpretation S T}
  (c : SheafPolynomialEndpointIso a A F) (s : S.signature.SortType)

variable {P Q k : Type u} [CommRing k]
  (forward : P → EndpointScalarProbe (A.str.carrier s) (F.str.carrier (a.onSort s)))
  (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) (A.str.carrier s))
  {Y : Scheme.{u}} (g : Y ⟶ X)

/-- Read the native comparison and its inverse on the actual test points
of the original two models. -/
noncomputable def nativeEndpointProbeValues : P ⊕ Q → Γ(Y, ⊤)
  | .inl i =>
    let probe := (forward i).pullback g
    ((c.toNativeModelIso Y g).hom.hom.onSort s probe.seed ≫ probe.readout).val.app (op ⊤) (1 : Γ(Y, ⊤))
  | .inr j =>
    let probe := (reverse j).pullback g
    ((c.toNativeModelIso Y g).inv.hom.onSort s probe.seed ≫ probe.readout).val.app (op ⊤) (1 : Γ(Y, ⊤))

/-- The native endpoint reads the same probes as the actual pulled module
isomorphism, in each direction. -/
theorem nativeEndpointProbeValues_eq_pullback :
    nativeEndpointProbeValues c s forward reverse g =
      endpointScalarProbeValues ((Scheme.Modules.pullback g).mapIso (c.onSort s))
        (fun i => (forward i).pullback g) (fun j => (reverse j).pullback g) := by
  funext slot
  cases slot with
  | inl i =>
    rw [nativeEndpointProbeValues, SheafPolynomialEndpointIso.toNativeModelIso_hom_apply,
      endpointScalarProbeValues_forward]
    rfl
  | inr j =>
    rw [nativeEndpointProbeValues, SheafPolynomialEndpointIso.toNativeModelIso_inv_apply,
      endpointScalarProbeValues_reverse]
    rfl

/-- Evaluating the prescribed polynomial on the actual native comparison
at a test scheme restricts its original scalar value along that test. -/
theorem nativeEndpointPolynomialProbeValue_eq_pullback (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k) :
    MvPolynomial.eval₂ (g.appTop.hom.comp coeff) (nativeEndpointProbeValues c s forward reverse g) p =
      g.appTop (endpointPolynomialProbeValue (c.onSort s) forward reverse coeff p) := by
  rw [nativeEndpointProbeValues_eq_pullback]
  exact endpointPolynomialProbeValue_pullback (c.onSort s) forward reverse coeff p g

end SHIGURE.PolynomialRealizations
