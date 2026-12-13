import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedNativeEndpointGL

/-! # Effective descent for the original two-frame chart GL family -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite PolynomialRealizations
open RealizationFamilies PolynomialCandidateIndependent

variable {X : Scheme.{u}} {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds U.signature}
    (A : SheafPolynomialModel X S m dA) (B : SheafPolynomialModel X U n dB)
    (a : Interpretation S U) (R : FppfCover.{u,u} X)
    (source : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((A.pullback (R.f r)).str.carrier s))
    (target : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((B.pullback (R.f r)).str.carrier (a.onSort s)))

/-- Keep the given framed matrices while replacing double overlap equations by all Proposition 7.9
test squares. -/
private def geometricConditionsEquiv :
    {G : ∀ r, ChartGL A B a R source target r // Compatible A B a R source target G} ≃
    {G : ∀ r, ChartGL A B a R source target r //
      EndpointNativeCoverCompatible R (fun r => (G r).evaluate)} :=
  Equiv.subtypeEquiv (Equiv.refl _) (compatible_iff_tests A B a R source target)

/-- The independent full matrix family with its pairwise overlap equations
recovers the whole endpoint through the same original fppf comparison. -/
def endpointEquiv :
    {G : ∀ r, ChartGL A B a R source target r // Compatible A B a R source target G} ≃
      SheafPolynomialEndpointIso a A B :=
  (geometricConditionsEquiv A B a R source target).trans (nativeChartEndpointEquiv A B a R source target)

/-- The pullback recovers the original full comparison on the selected member. -/
theorem endpointEquiv_recovers
    (G : {G : ∀ r, ChartGL A B a R source target r // Compatible A B a R source target G})
    (r : R.I₀) :
    ((endpointEquiv A B a R source target) G).pullback (R.f r) = (G.val r).evaluate :=
  nativeChartEndpointEquiv_recovers A B a R source target
    ((geometricConditionsEquiv A B a R source target) G) r

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
