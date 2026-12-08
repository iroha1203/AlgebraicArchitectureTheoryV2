import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedWholeMarkedHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinWholeNegative

/-! # The same compatible matrix comparison accepts the original pin and rejects its changed value

## Implementation notes

Use the familiar whole comparison of the nonlinear quadratic diagram and
its original fixed pin. On the actual affine common refinement, test the
same recovered full matrix family against both target values. The negative
comes from the existing rational point on the original D(3) chart.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL PolynomialCandidateRefinedEndpointGL

private abbrev D := originalPairwise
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
private theorem ranks (z : quadraticSpec.shape.Vertex) (s : (quadraticSpec.signature z).SortType) :
    quadraticSpec.rank z ((a z).onSort s) = quadraticSpec.rank z s := rfl

private abbrev law := D.originalPointLocalLaws
private abbrev targetRelations := polynomialCandidateTargetRelations_of_commonShape sameShape D.localDiagram law

private def identityEndpoint (w : quadraticSpec.shape.Vertex) :
    SheafPolynomialEndpointIso (a w) (D.globalModel w) (D.globalModel w) where
  onSort _ := Iso.refl _
  preserves := (SheafPolynomialHom.toIdentityChange (𝟙 (D.globalModel w))).preserves

private def rawIdentity : PolynomialCandidateGlobalHom.Raw D.localDiagram D.localDiagram ρ law law a α ha q := by
  refine ⟨identityEndpoint, ?_⟩
  rintro ⟨x, y, f⟩ s
  change (D.localDiagram.descendedChange law ⟨x, y, f⟩).onSort s ≫ 𝟙 _ =
    (𝟙 _ ≫ (D.localDiagram.descendedChange law ⟨x, y, f⟩).onSort s) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

private abbrev wholeEquiv :=
  PolynomialCandidateGlobalHom.homEquiv D.localDiagram D.localDiagram ρ law law targetRelations a α ha q

private def W : NativeWhole D D sameShape α := wholeEquiv rawIdentity

private theorem identityEndpoint_recovered (w : quadraticSpec.shape.Vertex) :
    nativeEndpoint D D sameShape a α ha W w = identityEndpoint w :=
  congrArg (fun cmp : PolynomialCandidateGlobalHom.Raw D.localDiagram D.localDiagram ρ law law a α ha q =>
    cmp.val w) (wholeEquiv.symm_apply_apply rawIdentity)

private abbrev block : quadraticSpec.FixedBlock := ()
private abbrev fixedSort : (quadraticSpec.fixedSignature block).SortType := false
private abbrev z := quadraticSpec.fixedVertex block
private abbrev s := (quadraticSpec.fixedNames block).val.onSort fixedSort
private abbrev pin := D.originalFixedComparisonPin block fixedSort
private abbrev R := PolynomialCandidateCommonRefinement.cover localCover localCover
private abbrev evaluate := refinedWholeMatrixHomEquiv D D sameShape a α ha q ranks
private def matrices : RefinedWholeMatrixGL D D sameShape a α ha q ranks := evaluate.symm W

private def matchPin (target : type_of% pin) : RefinedPinPair D D sameShape a where
  vertex := z
  sort := s
  arity := quadraticSpec.fixedRank block fixedSort
  source := pin
  target := target

private def fixedPinChartTest (target : type_of% pin) : Prop :=
  ∀ r : R.I₀, refinedWholePinMatrixSquare D D sameShape a α ha q ranks (matchPin target) matrices r

private theorem fixedPinChartTest_iff (target : type_of% pin) : fixedPinChartTest target ↔ pin = target := by
  have roundtrip : evaluate matrices = W := evaluate.apply_symm_apply W
  have test := refinedWholePinEquation_iff_matrix D D sameShape a α ha q ranks (matchPin target) matrices
  change originalPinEquation D D sameShape a α ha (matchPin target) (evaluate matrices) ↔
      fixedPinChartTest target at test
  rw [roundtrip] at test
  change pin ≫ ((nativeEndpoint D D sameShape a α ha W z).onSort s).hom = target ↔
      fixedPinChartTest target at test
  rw [identityEndpoint_recovered] at test
  simpa only [identityEndpoint, Iso.refl_hom, Category.comp_id] using test.symm

private abbrev three : localCover.I₀ := (1 : Fin 2)
private abbrev localPin := D.originalLocalFixedComparisonPin block fixedSort three

private theorem pin_ne_negative : pin ≠ -pin := by
  intro bad
  have read := congrArg (D.originalChartPin three z s) bad
  have negRead : D.originalChartPin three z s (-pin) = -localPin := by
    simp only [originalChartPin, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg (D.originalChartPin_fixed block fixedSort three)
  rw [D.originalChartPin_fixed block fixedSort three, negRead] at read
  haveI : IsIso localPin := by
    dsimp only [localPin, originalLocalFixedComparisonPin]
    infer_instance
  exact quadraticCoverThree_mono_ne_neg localPin read

/-- The literal common-chart matrices of the same whole comparison preserve
the actual named fixed pin and reject the negated value at that name. -/
theorem originalQuadraticRefinedMatrices_fixedPin : fixedPinChartTest pin ∧ ¬ fixedPinChartTest (-pin) :=
  ⟨(fixedPinChartTest_iff pin).2 rfl, fun bad => pin_ne_negative ((fixedPinChartTest_iff (-pin)).1 bad)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
