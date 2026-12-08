import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierFrameNames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeSharedCarrier
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis

/-! # Shared carrier frames on the actual quadratic D(2), D(3) cover -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL PolynomialCandidateComparisonFrames

private abbrev D := originalPairwise
private abbrev W := originalQuadraticIdentityComparison
private abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
private abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z := Iso.refl _
private theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _
private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm
private abbrev ranks (z : quadraticSpec.shape.Vertex) (s : (quadraticSpec.signature z).SortType) :
    quadraticSpec.rank z ((a z).onSort s) = quadraticSpec.rank z s := rfl

private abbrev z := homEdge.1
private abbrev s : (quadraticSpec.signature z).SortType := ActualModelExamples.SortName.parameter
private theorem shared : s ∈ quadraticSpec.sharedSorts homEdge := ⟨false, rfl⟩
private abbrev sourceFrame := D.originalSharedSourceFrame homEdge s shared
private abbrev targetFrame := rankFrame (ranks z s) (D.originalSharedTargetFrame homEdge s shared)
private abbrev endpoint := ((D.originalWholeEndpoint D sameShape a α ha W z).onSort s).hom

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

private abbrev three : localCover.I₀ := (1 : Fin 2)
private abbrev U := localCover.X three
private abbrev free := Marked.freeModuleSheaf U 1
private abbrev localTarget := rankFrame (ranks z s) (D.frame three z s)
private abbrev targetRead := freeChartLinearMapMatrixEquiv (Iso.refl free) localTarget
private noncomputable def changedTargetFrame := negativeIdentityIso _ ≪≫ targetFrame

private theorem changedTargetFrame_hom : changedTargetFrame.hom = -targetFrame.hom := by
  simp only [changedTargetFrame, Iso.trans_hom, negativeIdentityIso, Preadditive.neg_comp, Category.id_comp]

private theorem target_recovers :
    D.originalChartPin three z s targetFrame.hom = localTarget.hom :=
  D.originalChartPin_identityFrame_rank z s (D.originalSharedTargetOverlapOne homEdge s shared)
    (ranks z s) three

private theorem changedTarget_recovers :
    D.originalChartPin three z s changedTargetFrame.hom = -localTarget.hom := by
  rw [changedTargetFrame_hom]
  have readNeg : D.originalChartPin three z s (-targetFrame.hom) =
      -D.originalChartPin three z s targetFrame.hom := by
    simp only [originalChartPin, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  exact readNeg.trans (congrArg Neg.neg target_recovers)

private noncomputable def rationalAtThree : Γ(U, ⊤) →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      overlapToThree.appTop.hom)

private theorem localTarget_ne_negative : localTarget.hom ≠ -localTarget.hom := by
  intro bad
  have signs : (𝟙 free : free ⟶ free) = -𝟙 free := by
    apply (cancel_mono localTarget.hom).1
    simpa only [Preadditive.neg_comp, Category.id_comp] using bad
  let u := Marked.Examples.twoThreeRankOneFreeIso U
  have equal := congrArg (fun h : free ⟶ free => u.inv ≫ h ≫ u.hom) signs
  simp only [Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp, Iso.inv_hom_id] at equal
  have entries := congrArg (fun h : unitModule U ⟶ unitModule U =>
    rationalAtThree (h.val.app (op ⊤) (1 : Γ(U, ⊤)))) equal
  change rationalAtThree 1 = rationalAtThree (-1) at entries
  norm_num only [map_one, map_neg] at entries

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
