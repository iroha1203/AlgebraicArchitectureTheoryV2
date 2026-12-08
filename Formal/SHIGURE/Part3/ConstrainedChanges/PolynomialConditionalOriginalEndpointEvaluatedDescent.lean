import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFineReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointProbeEvaluation

/-! # Whole geometric endpoint descent retains its original polynomial probes -/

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

variable {P Q k : Type u} [CommRing k]

/-- A literal original-family readout determines the chart probe values
of the same whole endpoint. -/
theorem originalEndpointProbeReadout_of_recovery
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (s : sig.SortType)
    (forward : P → EndpointScalarProbe ((A).str.carrier s) (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) ((A).str.carrier s))
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)
    (whole : SheafPolynomialEndpointIso a A F)
    (recovers : originalCoverEndpoint E rank d cover D F a whole = L)
    (i : (Cᵣ).I₀) :
    sharedEndpointChartProbeValue E rank d cover D F a
        (originalEndpointFamilyOnSharedFrames E rank d cover D F a L) s forward reverse coeff p i =
      ((Cᵣ).f i).appTop (endpointPolynomialProbeValue (whole.onSort s) forward reverse coeff p) :=
  SHIGURE.PolynomialRealizations.sharedEndpointChartProbeValue_eq_global E rank d cover D F a
    (originalEndpointFamilyOnSharedFrames E rank d cover D F a L) s forward reverse coeff p i whole
    (originalEndpointFamily_normalized_readout E rank d cover D F a L whole (congrFun recovers) i)

/-- Geometric compatibility recovers the original whole endpoint, and
the chart probes compute the same restricted polynomial values. -/
theorem originalEndpoint_existsUnique_of_sharedGeometricOverlaps_with_probe
    (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))
    (s : sig.SortType)
    (forward : P → EndpointScalarProbe ((A).str.carrier s) (F.str.carrier (a.onSort s)))
    (reverse : Q → EndpointScalarProbe (F.str.carrier (a.onSort s)) ((A).str.carrier s))
    (coeff : k →+* Γ(X, ⊤)) (p : MvPolynomial (P ⊕ Q) k)
    (checks : PolynomialFixedEndpointPairwiseCompatible E rank d Cᵣ Dᵣ F a
      (originalEndpointFamilyOnSharedFrames E rank d cover D F a L)) :
    ∃! whole : SheafPolynomialEndpointIso a A F,
      originalCoverEndpoint E rank d cover D F a whole = L ∧
        ∀ i : (Cᵣ).I₀,
          sharedEndpointChartProbeValue E rank d cover D F a
              (originalEndpointFamilyOnSharedFrames E rank d cover D F a L) s forward reverse coeff p i =
            ((Cᵣ).f i).appTop (endpointPolynomialProbeValue (whole.onSort s) forward reverse coeff p) :=
  ExistsUnique.elim
    (originalEndpointFamily_recovers_of_sharedFrameOverlaps E rank d cover D F a L checks)
    (fun whole recovers unique =>
      ExistsUnique.intro whole
        ⟨recovers, fun i =>
          originalEndpointProbeReadout_of_recovery E rank d cover D F a L s forward reverse coeff p whole recovers i⟩
        (fun other result => unique other result.1))

end SHIGURE.PolynomialRealizations
