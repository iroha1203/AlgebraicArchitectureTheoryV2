import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoThreeMarkedAtlasInputs
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedMatrix
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasReadback

/-! # Lawful scalar arrays in independently chosen actual frames -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open AtlasExample (charts charts_cover_eq)

/-- Use the identity loop and equal ranks to verify Definition 8.5 shared compatibility within
either chart. -/
private theorem local_shared_square (badShared badParameter : Bool)
    (r : localCover.I₀) (e : spec.shape.Edge) (s : (spec.signature e.1).SortType)
    (hs : s ∈ spec.sharedSorts e) :
    ((framedOnCover badShared badParameter).frame r e.1 s).hom ≫ (native.edge e r).onSort s =
      (rankFrame (spec.sharedRanks e s hs) ((framedOnCover badShared badParameter).frame r e.2.1 s)).hom := by
  rcases e with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  change (frame badShared r s).hom ≫ 𝟙 _ = (rankFrame rfl (frame badShared r s)).hom
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans, Category.comp_id]

/-- Carry the local Definition 8.5 shared frame equations to the affine presentation via the cover
equality. -/
private theorem local_shared_transferred {X : Scheme} {C D : FppfCover X} (same : C = D)
    (A : FramedNativeAtlas spec C)
    (h : ∀ r e s (hs : s ∈ spec.sharedSorts e),
      (A.frame r e.1 s).hom ≫ (A.native.edge e r).onSort s =
        (rankFrame (spec.sharedRanks e s hs) (A.frame r e.2.1 s)).hom) :
    let B : FramedNativeAtlas spec D := same ▸ A
    ∀ r e s (hs : s ∈ spec.sharedSorts e),
      (B.frame r e.1 s).hom ≫ (B.native.edge e r).onSort s =
        (rankFrame (spec.sharedRanks e s hs) (B.frame r e.2.1 s)).hom := by
  cases same
  exact h

/-- The extracted shared matrix is the original framed identity even
when the second shared frame fails to glue globally. -/
theorem framedOnCharts_shared (badShared badParameter : Bool) (r : charts.I₀) :
    (framedOnCharts badShared badParameter).Shared r := by
  let A := framedOnCharts badShared badParameter
  intro e
  refine IndependentMarkedDiagram.specFramedShared_matrix (R := charts.X r) (S := spec.theory e.1) (T := spec.theory e.2.1)
    (m := spec.rank e.1) (n := spec.rank e.2.1) (spec.degree e.1) (spec.degree e.2.1)
    (A.model r e.1) (A.model r e.2.1) (A.frame r e.1) (A.frame r e.2.1)
    (spec.interpretation e) (A.edge r e) (spec.sharedSorts e) (spec.sharedRanks e) ?_
  exact local_shared_transferred charts_cover_eq.symm (framedOnCover badShared badParameter)
    (local_shared_square badShared badParameter) r e

/-- The actual original chart arrays with the nonlinear Law and local
generator preservation, before any marked compatibility test. -/
noncomputable def atlas (badShared badParameter : Bool) : ExplicitAffineAtlas spec charts :=
  (framedOnCharts badShared badParameter).toExplicit (framedOnCharts_shared badShared badParameter)

/-- Each chart contains the actual coefficient-residual verification of
the original quantity Law. The independently chosen frames remain in the
same chart core. -/
theorem chart_originalLaw (badShared badParameter : Bool) (r : charts.I₀) (j) (ν) :
    MvPolynomial.coeff ν ((spec.equation () ()).residual (((atlas badShared badParameter).core r).data.vertex ()) j) = 0 :=
  ((atlas badShared badParameter).core r).law () () j ν

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
