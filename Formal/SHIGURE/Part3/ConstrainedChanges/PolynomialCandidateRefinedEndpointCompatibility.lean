import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedChartGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapEquiv
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointPairwise

/-! # Pairwise compatibility gives the same local endpoint data on every test -/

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

variable (L : ∀ r, SheafPolynomialEndpointIso a (A.pullback (R.f r)) (B.pullback (R.f r)))

/-- Use quasi-coherence of both carriers to check the Proposition 7.9 overlap square for a pulled
isomorphism. -/
private theorem pairwiseOfPulledEndpoint (c : SheafPolynomialEndpointIso a A B) :
    PairwiseCompatible A B a R (endpointMaps A B a R (fun i => c.pullback (R.f i))) := by
  intro s
  exact pulledModuleMap_pairwise R (A.carrierRank s).1.quasiCoherent
    (B.carrierRank (a.onSort s)).1.quasiCoherent (c.onSort s).hom

/-- Use effective endpoint descent to transfer the Proposition 7.9 pairwise test to any compatible
cover family. -/
private theorem pairwiseOfActualCoverEndpoint (original : ActualCoverEndpoint a R A B) :
    PairwiseCompatible A B a R (endpointMaps A B a R original.val) :=
  let F := actualCoverEndpointEquiv (A := A) (B := B) a R
  let property (comparison : ActualCoverEndpoint a R A B) : Prop :=
    PairwiseCompatible A B a R (endpointMaps A B a R comparison.val)
  (F.surjective.forall (p := property)).2 (pairwiseOfPulledEndpoint A B a R) original

/-- Restrict to the literal double overlaps through the same effective
native endpoint and its exact restriction on the original cover. -/
theorem pairwiseCompatibleOfNative
    (h : EndpointNativeCoverCompatible R L) : PairwiseCompatible A B a R (endpointMaps A B a R L) :=
  pairwiseOfActualCoverEndpoint A B a R ⟨L, h⟩

/-- The literal double-overlap tests and the native all-test compatibility give the same endpoint condition. -/
theorem pairwiseCompatible_iff_tests :
    PairwiseCompatible A B a R (endpointMaps A B a R L) ↔ EndpointNativeCoverCompatible R L :=
  ⟨nativeCompatibleOfPairwise A B a R L, pairwiseCompatibleOfNative A B a R L⟩

variable
    (source : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((A.pullback (R.f r)).str.carrier s))
    (target : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (m s) ≅
      ((B.pullback (R.f r)).str.carrier (a.onSort s)))

/-- The GLs evaluated in their two actual frames satisfy the original
geometric module map squares on each literal double overlap. -/
abbrev Compatible (G : ∀ r, ChartGL A B a R source target r) : Prop :=
  PairwiseCompatible A B a R (fun r s => ((G r).evaluate.onSort s).hom)

/-- The actual double-overlap diagrams give the same canonical square on
every pair of lifts of a test scheme. -/
theorem compatible_iff_tests (G : ∀ r, ChartGL A B a R source target r) :
    Compatible A B a R source target G ↔
      EndpointNativeCoverCompatible R (fun r => (G r).evaluate) :=
  pairwiseCompatible_iff_tests A B a R (fun r => (G r).evaluate)

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
