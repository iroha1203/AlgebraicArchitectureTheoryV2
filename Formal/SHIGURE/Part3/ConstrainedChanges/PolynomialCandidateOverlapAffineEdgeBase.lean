import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapEndpoints

/-! # Rectangular carrier-family pullback along a map of spectra -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- The affine raw-family classifier commutes with the actual pullback
of a rectangular H in the two canonically pulled frames. -/
theorem affineRectangularFamily_pullback
    {R U : Type u} [CommRing R] [CommRing U] {A₀ B₀ : Theory.{u}}
    [IsEmpty A₀.signature.Rel] [IsEmpty A₀.signature.Partial]
    [IsEmpty B₀.signature.Rel] [IsEmpty B₀.signature.Partial]
    {m : A₀.signature.SortType → ℕ} {n : B₀.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds A₀.signature) (e : PrimitiveDegreeBounds B₀.signature)
    (A : SheafPolynomialModel (Spec (.of R)) A₀ m d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) B₀ n e.toSheaf)
    (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (b : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n s) ≅ B.str.carrier s)
    (i : Interpretation A₀ B₀) (H : SheafPolynomialChange i A B) (f : R →+* U) :
    let p := Spec.map (CommRingCat.ofHom f)
    specFreeChartCarrierNaturalsEquiv m n (A.pullback p).str.carrier (B.pullback p).str.carrier
      (canonicalPulledFrame m A.str.carrier a p) (canonicalPulledFrame n B.str.carrier b p)
      i.onSort (H.pullback p).onSort =
        (specFreeChartCarrierNaturalsEquiv m n A.str.carrier B.str.carrier a b i.onSort
          H.onSort).semanticBaseChange f := by
  let p := Spec.map (CommRingCat.ofHom f)
  have viewed := specFreeChartChangeEquiv_carriers d e (A.pullback p) (B.pullback p)
    (canonicalPulledFrame m A.str.carrier a p) (canonicalPulledFrame n B.str.carrier b p)
    i (H.pullback p)
  have mapped := specFreeChartChangeEquiv_pullback_val d e A B a b i H f
  have original := specFreeChartChangeEquiv_carriers d e A B a b i H
  exact viewed.symm.trans (mapped.trans
    (congrArg (fun N : NaturalLinearStateFamily R i.onSort m n => N.semanticBaseChange f) original))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
