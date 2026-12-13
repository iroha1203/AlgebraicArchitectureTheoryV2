import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedPulledModuleTest

/-! # Geometric endpoint agreements extend to every native overlap test -/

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

/-- Use quasi-coherence to take the canonical fppf descent datum for the Proposition 7.9 overlap
test. -/
private abbrev datum (M : X.Modules) (h : IsQuasiCoherentModule M) :=
  (fppfModuleComparison R).obj ⟨M, h⟩

/-- Obtain the source transitions in Proposition 7.9 from local freeness of the chosen source sort.
-/
private abbrev sourceDatum (s : S.signature.SortType) :=
  datum R (A.str.carrier s) (A.carrierRank s).1.quasiCoherent

/-- Use local freeness at the translated target sort for the other transitions in the Proposition
7.9 square. -/
private abbrev targetDatum (s : S.signature.SortType) :=
  datum R (B.str.carrier (a.onSort s)) (B.carrierRank (a.onSort s)).1.quasiCoherent

/-- On every literal double overlap, the maps represented by the two
original GLs commute with the two canonical carrier comparisons. -/
def PairwiseCompatible
    (maps : ∀ r, SheafPolynomialCarrierMaps a (A.pullback (R.f r)) (B.pullback (R.f r))) : Prop :=
  ∀ s, PolynomialModuleMarksPairwise R (sourceDatum A R s) (targetDatum B a R s)
    (fun r => maps r s)

variable (L : ∀ r, SheafPolynomialEndpointIso a (A.pullback (R.f r)) (B.pullback (R.f r)))

/-- Read the forward module maps of the original endpoint isomorphisms at each cover member. -/
abbrev endpointMaps : ∀ r, SheafPolynomialCarrierMaps a (A.pullback (R.f r)) (B.pullback (R.f r)) :=
  fun r s => ((L r).onSort s).hom

/-- The literal double-overlap module squares imply native compatibility on every test. -/
theorem nativeCompatibleOfPairwise
    (h : PairwiseCompatible A B a R (endpointMaps A B a R L)) : EndpointNativeCoverCompatible R L :=
  ⟨fun s {Y} q {r l} p t hp ht =>
    canonicalModulePairwise_comm (Y := Y) R (A.carrierRank s).1.quasiCoherent
      (B.carrierRank (a.onSort s)).1.quasiCoherent
      (fun i => endpointMaps A B a R L i s) (h s) q (i := r) (j := l) p t hp ht⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
