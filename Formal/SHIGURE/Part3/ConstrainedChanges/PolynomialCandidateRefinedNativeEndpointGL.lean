import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedChartGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapEquiv

/-! # Chart GL evaluation and the existing actual endpoint effectivity -/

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

/-- Use both chart frames to convert compatible Theorem 8.6 matrices into endpoint data for fppf
descent. -/
private def nativeChartFamilyEquiv :
    {G : ∀ r, ChartGL A B a R source target r //
      EndpointNativeCoverCompatible R (fun r => (G r).evaluate)} ≃
      ActualCoverEndpoint a R A B :=
  Equiv.subtypeEquiv
    (Equiv.piCongrRight (fun r => ChartGL.chartEquiv (source := source) (target := target) (r := r)))
    (fun _ => Iff.rfl)

/-- For the existing canonical native cover comparison, the charts keep
their full forward and inverse matrices at every actual member. -/
def nativeChartEndpointEquiv :
    {G : ∀ r, ChartGL A B a R source target r //
      EndpointNativeCoverCompatible R (fun r => (G r).evaluate)} ≃
      SheafPolynomialEndpointIso a A B :=
  (nativeChartFamilyEquiv A B a R source target).trans (actualCoverEndpointEquiv a R).symm

/-- The glued original endpoint restricts to the exact input GL comparison. -/
theorem nativeChartEndpointEquiv_recovers
    (G : {G : ∀ r, ChartGL A B a R source target r //
      EndpointNativeCoverCompatible R (fun r => (G r).evaluate)})
    (r : R.I₀) :
    ((nativeChartEndpointEquiv A B a R source target) G).pullback (R.f r) = (G.val r).evaluate := by
  let F := actualCoverEndpointEquiv (A := A) (B := B) a R
  let L := nativeChartFamilyEquiv A B a R source target G
  have h : F (F.symm L) = L := F.apply_symm_apply L
  exact congrArg (fun l : ActualCoverEndpoint a R A B => l.val r) h

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
