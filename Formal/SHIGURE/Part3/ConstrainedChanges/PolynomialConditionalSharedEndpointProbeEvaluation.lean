import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointPolynomialProbe
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDatumFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFamilyOnSharedFrames

/-!
# Recover the same nonconstant endpoint probes on the actual shared affine frames

## Implementation notes

The refined datum and the global endpoint pulled back to a chart present the source
carrier differently. The probe maps use the same source counit as endpoint recovery
so that the chart matrices evaluate the restricted global seed and functional. The
target already has the fixed pulled-back carrier.
-/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e) (a : Interpretation (equationTheory E) U)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "A" => polynomialDescendedModel E rank d cover D

/-- Apply the carrier functor to the refined descent counit to compare local and global endpoint
probes in Construction 8.8. -/
private noncomputable def sharedEndpointProbeSourceIso (i : (Cᵣ).I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback ((Cᵣ).f i)).obj ((A).str.carrier s) ≅ ((Dᵣ).obj i).str.carrier s :=
  (sheafPolynomialCarrier (X := (Cᵣ).X i) (T := equationTheory E) (n := rank) (d := d) s).mapIso
    (sharedEndpointRefinedSourceCounit E rank d cover D F i)

variable {P Q k : Type u} [CommRing k]

/-- Evaluate both original rectangular chart matrices on the restricted probes.
The source probes use the actual refined counit and the target stays fixed. -/
noncomputable def sharedEndpointChartProbeValue
    (L : SharedEndpointChartFamily E rank d cover D F a) (s : sig.SortType)
    (forward : P → EndpointScalarProbe ((A).str.carrier s) (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) ((A).str.carrier s))
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)
    (i : (Cᵣ).I₀) : Γ((Cᵣ).X i, ⊤) :=
  let f := (Cᵣ).f i
  let sourceIso := sharedEndpointProbeSourceIso E rank d cover D F i s
  framedEndpointPolynomialProbeValue ((L i).onSort s)
    (fun j => ((forward j).pullback f).transport sourceIso (Iso.refl _))
    (fun j => ((reverse j).pullback f).transport (Iso.refl _) sourceIso)
    (f.appTop.hom.comp coeff) p (refinedDatumSourceFrame E rank d cover D F i s)
    (sharedEndpointTargetFrame E rank d cover D F i (a.onSort s))

/-- Whole endpoint recovery implies the actual polynomial evaluation square.
In particular each polynomial may involve both nonconstant matrix directions. -/
theorem sharedEndpointChartProbeValue_eq_global
    (L : SharedEndpointChartFamily E rank d cover D F a) (s : sig.SortType)
    (forward : P → EndpointScalarProbe ((A).str.carrier s) (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) ((A).str.carrier s))
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)
    (i : (Cᵣ).I₀)
    (c : SheafPolynomialEndpointIso a A F)
    (reads : c.pullback ((Cᵣ).f i) = normalizedSharedEndpoint E rank d cover D F a L i) :
    SHIGURE.PolynomialRealizations.sharedEndpointChartProbeValue E rank d cover D F a L s forward reverse coeff p i =
      ((Cᵣ).f i).appTop (endpointPolynomialProbeValue (c.onSort s) forward reverse coeff p) := by
  let f := (Cᵣ).f i
  let sourceIso := sharedEndpointProbeSourceIso E rank d cover D F i s
  have transported : SheafPolynomialEndpointIso.conjugateByModelIso
      (sharedEndpointRefinedSourceCounit E rank d cover D F i).symm (Iso.refl _) (c.pullback f) = L i := by
    rw [reads]
    exact normalizedSharedEndpoint_recovers E rank d cover D F a L i
  have component : sourceIso.symm ≪≫ (Scheme.Modules.pullback f).mapIso (c.onSort s) ≪≫ Iso.refl _ =
      (L i).onSort s := by
    simpa only [sourceIso, sharedEndpointProbeSourceIso, SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
      SheafPolynomialEndpointIso.pullback_onSort, Functor.mapIso_symm, Functor.mapIso_refl, Iso.refl_symm] using
        (congrArg (fun endpoint => endpoint.onSort s) transported)
  unfold sharedEndpointChartProbeValue
  rw [framedEndpointPolynomialProbeValue_eq_value, ← component]
  exact (endpointPolynomialProbeValue_transport ((Scheme.Modules.pullback f).mapIso (c.onSort s))
    (fun j => (forward j).pullback f) (fun j => (reverse j).pullback f)
    (f.appTop.hom.comp coeff) p sourceIso (Iso.refl _)).trans
      (endpointPolynomialProbeValue_pullback (c.onSort s) forward reverse coeff p f)

end SHIGURE.PolynomialRealizations
