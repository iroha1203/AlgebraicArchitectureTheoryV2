import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeMatrixHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonCoverExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonLocal

/-! # Signed generator comparisons on the common refinement

API examples for Theorem 8.6 and the local bases of Proposition 7.9.
The two rank-one vertices have no operations or vertex laws. The edge
is the identity matrix. Changing the target sign therefore tests the
generator square independently of vertex laws and overlap equations.

## Implementation notes

Both endpoint families descend separately. Use the negative sign on the
source and the positive sign on the target throughout the original cover.
A generator square on every refined member would recover the rejected
original D(2) square. This isolates the generator test from the overlaps.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open SheafPolynomialTwoThreeDescentExamples QuadraticCoverExamples RawPairwiseGL
open PolynomialCandidateComparisonFrames PolynomialCandidateRefinedEndpointGL

/-- Fixture for Theorem 8.6.
The rank-one identity edge over the D(2), D(3) cover of Spec ℤ. -/
private abbrev D := originalPairwise
/-- Fixture for Theorem 8.6.
Compare the diagram to itself without reindexing its shape. -/
private abbrev sameShape : spec.shape = spec.shape := rfl
/-- Fixture for Theorem 8.6.
Use the identity quiver map on both vertices and the unique edge. -/
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
/-- Fixture for Theorem 8.6.
Use the common refinement even for two copies of the same cover. -/
private abbrev R := PolynomialCandidateCommonRefinement.cover localCover localCover
/-- Fixture for Theorem 8.6.
The identity interpretation preserves each rank by construction. -/
private abbrev ranks (v : spec.shape.Vertex) (s : (spec.signature v).SortType) :
    spec.rank v ((a v).onSort s) = spec.rank v s := rfl

/-- API lemma for Theorem 8.6.
Both vertex theory isomorphisms are identities, so the theory square is a unit law. -/
private theorem qAll (e : spec.shape.Edge) :
    Theory.ofInterpretation (spec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (spec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- API lemma for Theorem 8.6.
The original shape has exactly one generating edge. -/
private theorem onlyEdge (e : spec.shape.Edge) : e = edge := by
  rcases e with ⟨v, w, ⟨j, hv, hw⟩⟩
  subst v
  subst w
  cases j
  rfl

/-- Fixture for Theorem 8.6.
Use the uniform sign at both ends to obtain a local comparison. -/
private def uniformLocal :
    PolynomialCandidateLocalGlobalHom.Local D.localDiagram D.localDiagram ρ a α ha qAll := by
  refine ⟨D.originalChartLocalEndpoint D ρ a ranks (fun z r => sign true r z) ?_, ?_⟩
  · intro z r l s
    cases s
    exact sign_overlap_positive r l z
  · intro e r
    rw [onlyEdge e]
    exact sign_generator_actual r

/-- Fixture for Theorem 8.6.
Descend that comparison and read its matrices on the common refinement. -/
private def good := (refinedWholeMatrixHomEquiv D D sameShape a α ha qAll ranks).symm
  (PolynomialCandidateLocalGlobalHom.wholeHomDescentEquiv D.localDiagram D.localDiagram ρ
    D.originalPointLocalLaws D.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape sameShape D.localDiagram D.originalPointLocalLaws)
    a α ha qAll uniformLocal)

/-- API example for Theorem 8.6. The original uniform negative sign satisfies all refined generator equations. -/
theorem uniformSign_refinedGenerator (r : R.I₀) :
    refinedGeneratorMatrixSquare D D sameShape a α ha qAll ranks edge r
      ((good.val false).val r) ((good.val true).val r) :=
  good.property edge r

/-- Fixture for Theorem 8.6.
Fix a sign throughout the cover at each vertex. Reverse only the source. -/
private abbrev signs (z : spec.shape.Vertex) (r : localCover.I₀) :=
  sign (!(show Bool from z)) r z

/-- API lemma for Theorem 8.6.
A constant sign at a vertex commutes with the original transition functions. -/
private theorem signs_overlap (z : spec.shape.Vertex) (r l : localCover.I₀)
    (s : (spec.signature z).SortType) :
    ChartVertexOverlapMatrix D D z z (a z) (ranks z) (signs z) r l s := by
  cases s
  cases z
  · exact sign_overlap_positive r l false
  · change ChartVertexOverlapMatrix D D true true (a true) (ranks true)
      (fun i => sign false i true) r l ()
    unfold ChartVertexOverlapMatrix
    dsimp only [rankCastGL, ranks, sign]
    simp only [if_neg (by decide : false ≠ true), map_one, mul_one, one_mul]

/-- Fixture for Theorem 8.6.
Read each compatible family before imposing the generator equation. -/
private abbrev localEnds := D.originalChartLocalEndpoint D ρ a ranks signs signs_overlap

/-- Fixture for Theorem 8.6.
Use endpoint descent separately at each of the two vertices. -/
private abbrev descend := PolynomialCandidateLocalGlobalHom.vertexEquiv D.localDiagram D.localDiagram ρ a

/-- Fixture for Theorem 8.6.
The two descended isomorphisms are still independent. -/
private def ends (z : spec.shape.Vertex) : SheafPolynomialEndpointIso (a z) (D.globalModel z) (D.globalModel z) :=
  descend z (localEnds z)

/-- Fixture for Theorem 8.6.
Read a global endpoint in the two frames on the common cover. -/
private abbrev readGL (z : spec.shape.Vertex) :=
  endpointEquiv (D.globalModel z) (D.globalModel z) (a z) R
    (refinedSourceFrame (E := localCover) D z)
    (refinedTargetFrame (C := localCover) D sameShape a ranks z)

/-- Fixture for Theorem 8.6.
The resulting matrices include their overlap compatibility. -/
private def refinedEnds (z : spec.shape.Vertex) := (readGL z).symm (ends z)

/-- API lemma for Theorem 8.6.
Pullback recovers the same endpoint in each frame by the endpoint equivalence. -/
private theorem pull_ends (z : spec.shape.Vertex) (r : R.I₀) :
    (ends z).pullback (R.f r) = ((refinedEnds z).val r).evaluate := by
  have eq := endpointEquiv_recovers (D.globalModel z) (D.globalModel z) (a z) R
    (refinedSourceFrame (E := localCover) D z)
    (refinedTargetFrame (C := localCover) D sameShape a ranks z) (refinedEnds z) r
  have back : readGL z (refinedEnds z) = ends z := (readGL z).apply_symm_apply _
  exact (congrArg (fun c => c.pullback (R.f r)) back.symm).trans eq

/-- API lemma for Theorem 8.6.
Reading a putative comparison on the first original chart contradicts its generator equation. -/
private theorem noRaw (b : PolynomialCandidateGlobalHom.Raw D.localDiagram D.localDiagram ρ
    D.originalPointLocalLaws D.originalPointLocalLaws a α ha qAll) (h : b.val = ends) : False := by
  let C := PolynomialCandidateLocalGlobalHom.toLocal D.localDiagram D.localDiagram ρ
    D.originalPointLocalLaws D.originalPointLocalLaws a α ha qAll b
  have read : C.val = localEnds := by
    funext z
    change (descend z).symm (b.val z) = localEnds z
    rw [h]
    exact (descend z).symm_apply_apply (localEnds z)
  have square := C.property edge two
  rw [read] at square
  exact sign_generator_actual_negative square

/-- API counterexample for Theorem 8.6. With the two individually compatible endpoint families the refined
generator equations fail on at least one member of the common cover. -/
theorem oppositeSigns_not_refinedGenerator :
    ¬ ∀ r : R.I₀, refinedGeneratorMatrixSquare D D sameShape a α ha qAll ranks edge r
      ((refinedEnds false).val r) ((refinedEnds true).val r) := by
  intro h
  refine noRaw ⟨ends, ?_⟩ rfl
  intro e
  rw [onlyEdge e]
  let H := D.localDiagram.descendedChange D.originalPointLocalLaws edge
  apply (originalGeneratorSquare_iff_pullback R (α false) (α true)
    (ha false) (ha true) H H q (ends false) (ends true)).2
  intro r
  rw [pull_ends false r, pull_ends true r]
  exact (refinedGeneratorMatrixSquare_iff D D sameShape a α ha qAll ranks edge r
    ((refinedEnds false).val r) ((refinedEnds true).val r)).1 (h r)

/-- API test for Theorem 8.6. The same refined chart and the same edge
accept the uniform comparison and reject the two opposite signs. -/
theorem refinedGenerator_pair :
    ∃ r : R.I₀, refinedGeneratorMatrixSquare D D sameShape a α ha qAll ranks edge r
        ((good.val false).val r) ((good.val true).val r) ∧
      ¬ refinedGeneratorMatrixSquare D D sameShape a α ha qAll ranks edge r
        ((refinedEnds false).val r) ((refinedEnds true).val r) := by
  obtain ⟨r, bad⟩ := Classical.not_forall.mp oppositeSigns_not_refinedGenerator
  exact ⟨r, uniformSign_refinedGenerator r, bad⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample
