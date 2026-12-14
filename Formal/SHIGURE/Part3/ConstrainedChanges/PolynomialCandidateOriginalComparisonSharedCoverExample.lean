import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeNegative
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierFrameNames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeSharedCarrier
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis

/-! # Shared carrier frames on the actual quadratic D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL PolynomialCandidateComparisonFrames

/-- Use the quadratic pairwise transitions on D(2) and D(3) to construct the shared frames of
Proposition 7.9. -/
private abbrev D := originalPairwise
/-- Test the shared parameter condition of Definition 8.5 on the whole quadratic identity
comparison. -/
private abbrev W := originalQuadraticIdentityComparison
/-- Reflexivity places both shared occurrences on the same quadratic shape for the comparison of
Definition 8.5. -/
private abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
/-- Use the unchanged shape to identify the generator carrying the shared parameter on both sides in
Definition 8.5. -/
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
/-- Use identity interpretation to retain the parameter sort when reading the shared component of
Theorem 8.6. -/
private abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
/-- Fix the identity theory isomorphism for the quadratic shared frame test of Theorem 8.6. -/
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z := Iso.refl _
/-- The interpretation identity law supplies the prescribed base map for reading the shared endpoint
in Theorem 8.6. -/
private theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _
/-- Cancel identity theory arrows to supply generator squares for shared GL recovery in Theorem 8.6.
-/
private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm
/-- Reflexive rank agreement aligns the parameter frames for the shared identity condition of
Proposition 7.9. -/
private abbrev ranks (z : quadraticSpec.shape.Vertex) (s : (quadraticSpec.signature z).SortType) :
    quadraticSpec.rank z ((a z).onSort s) = quadraticSpec.rank z s := rfl

/-- Choose the source of the forward quadratic generator to test a shared carrier in Proposition
7.9. -/
private abbrev z := homEdge.1
/-- Select the parameter sort at the source vertex for the fixed carrier test of Proposition 7.9. -/
private abbrev s : (quadraticSpec.signature z).SortType := ActualModelExamples.SortName.parameter
/-- The fixed inclusion sends false to the parameter sort, so Proposition 7.9 requires identity
there. -/
private theorem shared : s ∈ quadraticSpec.sharedSorts homEdge := ⟨false, rfl⟩
/-- Use the shared sort witness to obtain the source frame from identity transitions in Proposition
7.9. -/
private abbrev sourceFrame := D.originalSharedSourceFrame homEdge s shared
/-- Use the common rank to express the shared target frame in the source coordinates of Proposition
7.9. -/
private abbrev targetFrame := rankFrame (ranks z s) (D.originalSharedTargetFrame homEdge s shared)
/-- Read the quadratic identity on the parameter carrier for the shared frame test of Definition
8.5. -/
private abbrev endpoint := ((D.originalWholeEndpoint D sameShape a α ha W z).onSort s).hom

/-- Cancel the invertible fixed pin to deduce identity on the shared carrier in Proposition 7.9. -/
private theorem endpoint_identity : endpoint = 𝟙 _ := by
  let block : quadraticSpec.FixedBlock := ()
  let fixedSort : (quadraticSpec.fixedSignature block).SortType := false
  let pin := D.originalFixedComparisonPin block fixedSort
  haveI : IsIso pin := by
    dsimp only [pin, originalFixedComparisonPin]
    infer_instance
  have preserves : pin ≫ endpoint = pin :=
    originalQuadraticIdentityComparison_preserves_fixedPin fixedSort
  apply (cancel_epi pin).1
  exact preserves.trans (Category.comp_id pin).symm

/-- Trivial rank transport identifies the two shared frames built from identity transitions in
Proposition 7.9. -/
private theorem frames_agree : sourceFrame = targetFrame := by
  change D.originalIdentityCarrierFrame z s (D.originalSharedSourceOverlapOne homEdge s shared) =
    rankFrame rfl (D.originalIdentityCarrierFrame z s (D.originalSharedTargetOverlapOne homEdge s shared))
  simp only [rankFrame, eqToIso_refl, Iso.refl_trans]

/-- The same whole quadratic comparison preserves the generated frames
of the original shared source and target occurrences. -/
theorem originalQuadraticIdentityComparison_preserves_sharedCarrier :
    sourceFrame.hom ≫ endpoint = targetFrame.hom := by
  rw [endpoint_identity]
  exact (Category.comp_id _).trans (congrArg Iso.hom frames_agree)

/-- Its actual recovered GL is the identity on the original shared
parameter on both D(2) and D(3). -/
theorem originalQuadraticIdentityComparison_sharedCarrier_GL_one (r : localCover.I₀) :
    (D.originalWholeChartGL D sameShape a α ha W ranks z r).matrices s = 1 :=
  (D.originalWholeIdentityCarrier_iff_GL_one D sameShape a α ha q W ranks z s
    (D.originalSharedSourceOverlapOne homEdge s shared)
    (D.originalSharedTargetOverlapOne homEdge s shared)).1
      originalQuadraticIdentityComparison_preserves_sharedCarrier r

/-- Test the changed shared frame on D(3), where rational evaluation distinguishes the signs in
Theorem 8.6. -/
private abbrev three : localCover.I₀ := (1 : Fin 2)
/-- Work over the D(3) cover scheme to restrict the global frame equation of Proposition 7.9. -/
private abbrev U := localCover.X three
/-- The quadratic parameter has rank one, so a free line supplies the source of both frame maps in
Theorem 8.6. -/
private abbrev free := Marked.freeModuleSheaf U 1
/-- Align the D(3) target frame with the source rank to read the shared component in Theorem 8.6. -/
private abbrev localTarget := rankFrame (ranks z s) (D.frame three z s)
/-- Use the free line and aligned target frame to detect distinct shared maps by their matrices in
Theorem 8.6. -/
private abbrev targetRead := freeChartLinearMapMatrixEquiv (Iso.refl free) localTarget
/-- Precompose the target frame with negative identity to test shared carrier preservation in
Proposition 7.9. -/
private noncomputable def changedTargetFrame := negativeIdentityIso _ ≪≫ targetFrame

/-- Use bilinearity of composition to express the changed frame as a negative map before restriction
in Theorem 8.6. -/
private theorem changedTargetFrame_hom : changedTargetFrame.hom = -targetFrame.hom := by
  simp only [changedTargetFrame, Iso.trans_hom, negativeIdentityIso, Preadditive.neg_comp, Category.id_comp]

/-- Use trivial target transitions to identify the descended shared frame on D(3) in Theorem 8.6. -/
private theorem target_recovers :
    D.originalChartPin three z s targetFrame.hom = localTarget.hom :=
  D.originalChartPin_identityFrame_rank z s (D.originalSharedTargetOverlapOne homEdge s shared)
    (ranks z s) three

/-- Apply additivity of chart restriction to read the altered target as the opposite local frame in
Theorem 8.6. -/
private theorem changedTarget_recovers :
    D.originalChartPin three z s changedTargetFrame.hom = -localTarget.hom := by
  rw [changedTargetFrame_hom]
  have readNeg : D.originalChartPin three z s (-targetFrame.hom) =
      -D.originalChartPin three z s targetFrame.hom := by
    simp only [originalChartPin, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  exact readNeg.trans (congrArg Neg.neg target_recovers)

/-- The D(3) frame is monic, so rational evaluation distinguishes the two frame maps in Theorem 8.6.
-/
private theorem localTarget_ne_negative : localTarget.hom ≠ -localTarget.hom :=
  quadraticCoverThree_mono_ne_neg localTarget.hom

/-- The GL read from that same whole comparison rejects a genuine
sign change of the target shared frame on D(3). -/
theorem originalQuadraticIdentityComparison_rejects_changedSharedCarrier_matrix :
    ((D.originalWholeChartGL D sameShape a α ha W ranks z three).matrices s).val *
      freeChartLinearMapMatrixEquiv (Iso.refl free) (D.frame three z s)
        (D.originalChartPin three z s sourceFrame.hom) ≠
      targetRead (D.originalChartPin three z s changedTargetFrame.hom) := by
  intro bad
  have good := (D.originalWholeChartPin_iff_matrix D sameShape a α ha q W ranks z s
    sourceFrame.hom targetFrame.hom).1 originalQuadraticIdentityComparison_preserves_sharedCarrier three
  have equal : D.originalChartPin three z s targetFrame.hom =
      D.originalChartPin three z s changedTargetFrame.hom :=
    targetRead.injective (good.symm.trans bad)
  exact localTarget_ne_negative (target_recovers.symm.trans (equal.trans changedTarget_recovers))

/-- The same whole comparison fails to preserve the altered shared frame
on the global original model. -/
theorem originalQuadraticIdentityComparison_rejects_changedSharedCarrier :
    sourceFrame.hom ≫ endpoint ≠ changedTargetFrame.hom := by
  intro bad
  exact originalQuadraticIdentityComparison_rejects_changedSharedCarrier_matrix
    ((D.originalWholeChartPin_iff_matrix D sameShape a α ha q W ranks z s
      sourceFrame.hom changedTargetFrame.hom).1 bad three)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
