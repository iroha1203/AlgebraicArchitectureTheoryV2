import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWholeChartInputRoundtrip
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonCoverExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonWhole

/-! # Whole Execution of the original signed comparison on D(2) and D(3) -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open SheafPolynomialTwoThreeDescentExamples QuadraticCoverExamples
open RawPairwiseGL

/-- Use reflexivity of the two-vertex shape to compare the signed diagram with itself in Theorem
8.6. -/
private abbrev sameShape : spec.shape = spec.shape := rfl
/-- Identify both copies of the unique generator by the common shape for the sign comparison of
Definition 8.5. -/
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
/-- Take the integral chart family with identity transitions as both diagrams in the gluing example
of Theorem 8.6. -/
private abbrev D := originalPairwise

/-- Use the fixed endpoints and singleton label to reduce all edge tests to one arrow in Definition
8.5. -/
private theorem edge_eq (e : spec.shape.Edge) : e = edge := by
  rcases e with ⟨v, w, ⟨j, hv, hw⟩⟩
  subst v
  subst w
  cases j
  rfl

/-- Extend the theory square to all edges by uniqueness of the generator in the example for
Definition 8.5. -/
private theorem qAll (e : spec.shape.Edge) :
    Theory.ofInterpretation (spec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (spec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rw [edge_eq e]
  exact q

/-- The identity interpretation preserves rank one at both vertices, allowing the sign matrices of
Definition 8.5. -/
private abbrev ranks (v : spec.shape.Vertex) (s : (spec.signature v).SortType) :
    spec.rank v ((a v).onSort s) = spec.rank v s := rfl

/-- Use negative identity at both vertices on both charts to test gluing in Theorem 8.6. -/
private abbrev G (v : spec.shape.Vertex) (r : localCover.I₀) :=
  sign true r v

/-- Use the single sort and uniform sign calculation to supply every overlap equation for descent in
Theorem 8.6. -/
private theorem overlap (v : spec.shape.Vertex) (r l : localCover.I₀)
    (s : (spec.signature v).SortType) :
    ChartVertexOverlapMatrix D D v v (a v) (ranks v) (G v) r l s := by
  cases s
  exact sign_overlap_positive r l v

/-- Use the unique edge with identity matrix to verify the sign comparison squares in Definition
8.5. -/
private theorem generator (e : spec.shape.Edge) (r : localCover.I₀) :
    ChartGeneratorMatrixSquare D D r e
      (PolynomialCandidateGlobalHom.targetEdge ρ e) (a e.1) (a e.2.1)
      (ranks e.1) (ranks e.2.1) (α e.1) (α e.2.1) (ha e.1) (ha e.2.1) (qAll e)
      (G e.1 r) (G e.2.1 r) := by
  rw [edge_eq e]
  exact sign_generator_positive r

/-- Use the identity theory data and generator squares to type local sign comparisons in Theorem
8.6. -/
private abbrev Local :=
  PolynomialCandidateLocalGlobalHom.Local D.localDiagram D.localDiagram ρ a α ha qAll

/-- Use chart laws and shape equality to form whole comparisons on the two-vertex diagram in Theorem
8.6. -/
private abbrev Whole :=
  PolynomialCandidateGlobalHom.Whole D.localDiagram D.localDiagram ρ D.originalPointLocalLaws
    D.originalPointLocalLaws
    (polynomialCandidateTargetRelations_of_commonShape sameShape D.localDiagram D.originalPointLocalLaws) α

/-- Specialize comparison descent to the two-chart sign example to test both recovery directions of
Theorem 8.6. -/
private def wholeEquiv : Local ≃ Whole :=
  D.originalChartWholeHomEquiv D sameShape a α ha qAll

/-- Use the overlap and edge checks to assemble the negative local comparison of Theorem 8.6. -/
private def localSignComparison : Local :=
  D.originalChartLocalComparison D ρ a ranks α ha qAll G overlap generator

/-- The uniform negative GL on the actual two-chart cover produces a
natural isomorphism on the entire original Execution diagram. -/
def signWholeComparison : Whole :=
  D.originalChartWholeComparison D sameShape a α ha qAll ranks G overlap generator

/-- The actual whole comparison restricts to the original signed endpoint
families and the original generator square on both cover members. -/
theorem signWholeComparison_recovers :
    wholeEquiv.symm signWholeComparison = localSignComparison :=
  D.originalChartWholeComparison_recovers D sameShape a α ha qAll ranks G overlap generator

/-- Gluing the actual local reader recovers the entire natural
isomorphism on Execution. -/
theorem signWholeComparison_roundtrip :
    wholeEquiv (wholeEquiv.symm signWholeComparison) = signWholeComparison :=
  wholeEquiv.right_inv signWholeComparison

/-- Use the mixed signs over D(2) to test whether both endpoints extend to a whole comparison in
Theorem 8.6. -/
private abbrev changedEndpoint (v : spec.shape.Vertex) :=
  D.chartVertexEndpoint D two v v (a v) (ranks v) (mixedSign two v)

/-- A whole comparison restricting to the changed signs over D(2)
would give the rejected square of the same original generator. -/
theorem noWholeComparison_with_changedSigns :
    ¬ ∃ C : Whole,
      ((wholeEquiv.symm C).val false).val two = changedEndpoint false ∧
      ((wholeEquiv.symm C).val true).val two = changedEndpoint true := by
  rintro ⟨C, source, target⟩
  have square : SheafPolynomialRawComparisonSquare (α false) (α true) (ha false) (ha true)
      (D.edge edge two) (D.edge edge two) q
      (((wholeEquiv.symm C).val false).val two, ((wholeEquiv.symm C).val true).val two) :=
    (wholeEquiv.symm C).property edge two
  rw [source, target] at square
  exact sign_generator_actual_negative square

/-- Reading the actual whole sign comparison gives the exact authored
GL at each vertex of both original charts. -/
theorem signWholeComparison_readOriginalGL :
    D.originalWholeChartGL D sameShape a α ha signWholeComparison ranks = G :=
  D.originalChartWholeComparison_readGL D sameShape a α ha qAll ranks G overlap generator

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample
