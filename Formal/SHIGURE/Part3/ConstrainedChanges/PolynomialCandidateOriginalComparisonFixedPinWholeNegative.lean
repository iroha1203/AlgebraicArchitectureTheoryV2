import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeExample
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholePin

/-! # The same whole quadratic comparison rejects a changed fixed pin -/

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
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z :=
  Iso.refl _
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

private abbrev block : quadraticSpec.FixedBlock := ()
private abbrev fixedSort : (quadraticSpec.fixedSignature block).SortType := false
private abbrev z := quadraticSpec.fixedVertex block
private abbrev t := (quadraticSpec.fixedNames block).val.onSort fixedSort
private abbrev three : localCover.I₀ := (1 : Fin 2)
private abbrev U := localCover.X three
private abbrev free := Marked.freeModuleSheaf U 1
private abbrev p := D.originalFixedComparisonPin block fixedSort
private abbrev localPin := D.originalLocalFixedComparisonPin block fixedSort three
private abbrev targetFrame := rankFrame (ranks z t) (D.frame three z ((a z).onSort t))
private abbrev targetRead := freeChartLinearMapMatrixEquiv (Iso.refl free) targetFrame

private noncomputable def rationalAtThree : Γ(U, ⊤) →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      overlapToThree.appTop.hom)

/-- A monomorphism from the free line on the original D(3) chart
is distinct from its negative, as detected by the same rational point. -/
theorem quadraticCoverThree_mono_ne_neg {A : U.Modules} (f : free ⟶ A) [Mono f] : f ≠ -f := by
  intro bad
  have opposite : (𝟙 free : free ⟶ free) = -𝟙 free := by
    apply (cancel_mono f).1
    simpa only [Preadditive.neg_comp, Category.id_comp] using bad
  let u := Marked.Examples.twoThreeRankOneFreeIso U
  have equal := congrArg (fun h : free ⟶ free => u.inv ≫ h ≫ u.hom) opposite
  simp only [Category.id_comp, Preadditive.comp_neg, Preadditive.neg_comp, Iso.inv_hom_id] at equal
  have signs := congrArg (fun h : unitModule U ⟶ unitModule U =>
    rationalAtThree (h.val.app (op ⊤) (1 : Γ(U, ⊤)))) equal
  change rationalAtThree 1 = rationalAtThree (-1) at signs
  norm_num only [map_one, map_neg] at signs

private theorem localPin_ne_negative : localPin ≠ -localPin := by
  haveI : IsIso localPin := by
    dsimp only [localPin, originalLocalFixedComparisonPin]
    infer_instance
  exact quadraticCoverThree_mono_ne_neg localPin

private theorem chartPin_negative : D.originalChartPin three z t (-p) = -localPin := by
  have reads : D.originalChartPin three z t (-p) = -(D.originalChartPin three z t p) := by
    simp only [originalChartPin, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  exact reads.trans (congrArg Neg.neg (D.originalChartPin_fixed block fixedSort three))

/-- On D(3), the GL read from the actual whole identity comparison carries
the original pin to its original target matrix and rejects the negated target. -/
theorem originalQuadraticIdentityComparison_rejects_negatedFixedPin_matrix :
    ((D.originalWholeChartGL D sameShape a α ha W ranks z three).matrices t).val *
      freeChartLinearMapMatrixEquiv (Iso.refl free) (D.frame three z t)
        (D.originalChartPin three z t p) ≠ targetRead (D.originalChartPin three z t (-p)) := by
  intro bad
  have preserves := originalQuadraticIdentityComparison_preserves_fixedPin fixedSort
  have good := (D.originalWholeChartPin_iff_matrix D sameShape a α ha q W ranks z t p p).1 preserves three
  have square : D.originalChartPin three z t p = D.originalChartPin three z t (-p) :=
    targetRead.injective (good.symm.trans bad)
  have sourceRead : D.originalChartPin three z t p = localPin :=
    D.originalChartPin_fixed block fixedSort three
  exact localPin_ne_negative (sourceRead.symm.trans (square.trans chartPin_negative))

/-- The original whole Execution isomorphism exists independently of the
fixed condition. It fails when the original target pin is negated. -/
theorem originalQuadraticIdentityComparison_rejects_negatedFixedPin :
    p ≫ ((D.originalWholeEndpoint D sameShape a α ha W z).onSort t).hom ≠ -p := by
  intro bad
  exact originalQuadraticIdentityComparison_rejects_negatedFixedPin_matrix
    ((D.originalWholeChartPin_iff_matrix D sameShape a α ha q W ranks z t p (-p)).1 bad three)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
