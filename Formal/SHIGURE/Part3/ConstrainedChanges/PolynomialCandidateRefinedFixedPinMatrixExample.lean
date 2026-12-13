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

/-- Use the same quadratic cover datum at both ends to test the Definition 8.5 fixed mark equation.
-/
private abbrev D := originalPairwise
/-- Identify the quadratic presentation with itself to compare two fixed pin values under Definition
8.5. -/
private abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
/-- Keep every quadratic vertex and generator fixed in the Definition 8.5 test by reindexing along
reflexivity. -/
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
/-- Choose identity interpretations so the Definition 8.5 test varies only the target mark at its
original sort. -/
private abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
/-- Fix identity theory isomorphisms for the Definition 8.5 comparison over the unchanged quadratic
diagram. -/
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z := Iso.refl _
/-- Identify each identity interpretation with its theory arrow to type the Definition 8.5
comparison squares. -/
private theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _
/-- Use the identity laws at both endpoints to check the Definition 8.5 square on every quadratic
generator. -/
private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm
/-- Use the unchanged sorts to match the carrier ranks for the Theorem 8.6 matrix extraction. -/
private theorem ranks (z : quadraticSpec.shape.Vertex) (s : (quadraticSpec.signature z).SortType) :
    quadraticSpec.rank z ((a z).onSort s) = quadraticSpec.rank z s := rfl

/-- Choose the whole quadratic identity so the Definition 8.5 pin test detects any change of target
value. -/
private abbrev W := originalQuadraticIdentityComparison

/-- Select the unique fixed block of the quadratic specification for the Definition 8.5 comparison
test. -/
private abbrev block : quadraticSpec.FixedBlock := ()
/-- Choose the sort labelled false in this block to test one Definition 8.5 fixed identification. -/
private abbrev fixedSort : (quadraticSpec.fixedSignature block).SortType := false
/-- Read the vertex named by the fixed block to locate the Definition 8.5 matrix test. -/
private abbrev z := quadraticSpec.fixedVertex block
/-- Use the fixed name's sort map to select the ambient carrier for the Definition 8.5 pin equation.
-/
private abbrev s := (quadraticSpec.fixedNames block).val.onSort fixedSort
/-- Take the original descended fixed map as the common source for both Definition 8.5 sign tests.
-/
private abbrev pin := D.originalFixedComparisonPin block fixedSort
/-- Refine the quadratic cover against itself to test all Theorem 8.6 chart matrices simultaneously.
-/
private abbrev R := PolynomialCandidateCommonRefinement.cover localCover localCover
/-- Use the identity theory squares and matching ranks for the Theorem 8.6 matrix comparison
equivalence. -/
private abbrev evaluate := refinedWholeMatrixHomEquiv D D sameShape a α ha q ranks
/-- Extract one family from the whole identity by Theorem 8.6 and use it for both target signs. -/
private def matrices : RefinedWholeMatrixGL D D sameShape a α ha q ranks := evaluate.symm W

/-- Pair a proposed target with the original Definition 8.5 fixed map at the same vertex, sort and
block rank. -/
private def matchPin (target : type_of% pin) : RefinedPinPair D D sameShape a where
  vertex := z
  sort := s
  arity := quadraticSpec.fixedRank block fixedSort
  source := pin
  target := target

/-- Test the proposed Definition 8.5 target against the identity comparison matrices on every
refined chart. -/
private def fixedPinChartTest (target : type_of% pin) : Prop :=
  ∀ r : R.I₀, refinedWholePinMatrixSquare D D sameShape a α ha q ranks (matchPin target) matrices r

/-- Use Theorem 8.6 recovery of the identity comparison to reduce the chart tests to equality of
fixed maps. -/
private theorem fixedPinChartTest_iff (target : type_of% pin) : fixedPinChartTest target ↔ pin = target := by
  have roundtrip : evaluate matrices = W := evaluate.apply_symm_apply W
  have test := refinedWholePinEquation_iff_matrix D D sameShape a α ha q ranks (matchPin target) matrices
  change originalPinEquation D D sameShape a α ha (matchPin target) (evaluate matrices) ↔
      fixedPinChartTest target at test
  rw [roundtrip] at test
  change pin ≫ ((nativeEndpoint D D sameShape a α ha W z).onSort s).hom = target ↔
      fixedPinChartTest target at test
  have identity : ((nativeEndpoint D D sameShape a α ha W z).onSort s).hom =
      𝟙 ((D.globalModel z).str.carrier s) := originalQuadraticIdentityComparison_onSort z s
  rw [identity, Category.comp_id] at test
  exact test.symm

/-- Select D(3) for its rational test distinguishing the two signs of the Definition 8.5 fixed map.
-/
private abbrev three : localCover.I₀ := (1 : Fin 2)
/-- Restrict the chosen fixed identification to D(3) to use its invertibility in the Definition 8.5
sign test. -/
private abbrev localPin := D.originalLocalFixedComparisonPin block fixedSort three

/-- Use the D(3) rational test on the local isomorphism to exclude equality of opposite Definition
8.5 pins. -/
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
