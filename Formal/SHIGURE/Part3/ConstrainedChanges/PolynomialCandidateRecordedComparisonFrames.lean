import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEvaluatedVertexComparison

/-! # Frames over the comparison of two recorded candidates

## Implementation notes

Pull the actual evaluation tests back along each leg of the common
refinement. The source rank of a translated sort is identified by
the rank declaration of Definition 8.5 before taking GL matrices.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateGlobalHom
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames PolynomialCandidateCommonRefinement

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}
    (D : MarkedAffineCandidate P T) (F : MarkedAffineCandidate Q T)

/-- For Theorem 8.6 this frame on a refinement uses the very counit
test of the evaluation, along the given leg to the original member. -/
def refinedFrame {R : FppfCover.{u,u} T.left}
    (f : R.toPreZeroHypercover.Hom (affineAtlasCover D.U).toPreZeroHypercover)
    (r : R.I₀) (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (R.X r) (P.rank z s) ≅
      ((D.evaluate.val.model z).pullback (R.f r)).str.carrier s :=
  let i := f.s₀ r
  let t := D.D.evaluationTest (T := T) (U := D.U) D.overlap D.arrays D.fixed D.common D.sections i
  let M := (D.evaluate.val.model z).str.carrier s
  pullFreeFrame (f.h₀ r) (t.frame z s) ≪≫
    (Scheme.Modules.pullbackComp (f.h₀ r) ((affineAtlasCover D.U).f i)).app M ≪≫
    (Scheme.Modules.pullbackCongr (f.w₀ r)).app M

/-- The actual geometric common refinement of Theorem 8.6 allows
two separately chosen affine open covers of the same base. -/
abbrev comparisonCover := cover (affineAtlasCover D.U) (affineAtlasCover F.U)

/-- The left leg reads the source array frames of Definition 8.5. -/
abbrev sourceFrame (z : P.shape.Vertex) (r : (D.comparisonCover F).I₀)
    (s : (P.signature z).SortType) :=
  D.refinedFrame (R := D.comparisonCover F) (left (affineAtlasCover D.U) (affineAtlasCover F.U)) r z s

/-- The right leg reads the target array frames for Theorem 8.6 after
the rank transport specified by the original translation. -/
abbrev targetFrame (ρ : P.shape.Vertex ⥤q Q.shape.Vertex)
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory (ρ.obj z)))
    (ranks : ∀ z s, Q.rank (ρ.obj z) ((a z).onSort s) = P.rank z s)
    (z : P.shape.Vertex) (r : (D.comparisonCover F).I₀) (s : (P.signature z).SortType) :=
  rankFrame (ranks z s) (F.refinedFrame (R := D.comparisonCover F)
    (right (affineAtlasCover D.U) (affineAtlasCover F.U)) r (ρ.obj z) ((a z).onSort s))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
