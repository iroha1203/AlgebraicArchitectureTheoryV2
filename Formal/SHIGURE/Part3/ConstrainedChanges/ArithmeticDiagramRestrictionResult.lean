import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramCombinedRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionExample
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelectedSemantics
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionChange
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticIndexedSelectionRead

/-! # Evaluating the actual restriction of the two-Law diagram -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.ArithmeticContextExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals RichProperWholeFixture DeclarationContext RealizationFamilies
  ActualModelExamples ArithmeticSupport

open DiagramLaws PolynomialIndexedProperContextExample

/-- The original diagram with both equations over the integers. -/
def both : SemanticDiagram pair.compile ℤ := pair.pack diagram holds

/-- Apply the original name selection, then the proper declaration restriction. -/
def result : SemanticDiagram restriction.target ℤ :=
  restriction.semantic (selectObject (fun _ : Discrete PUnit.{1} => pair)
    (fun _ _ => {false}) (Discrete.mk PUnit.unit) both)

/-- The quantity equation is valid over every test algebra on the resulting diagram. -/
theorem result_holds : restriction.laws.Holds result :=
  restriction.semantic_holds _

/-- The restricted edge still acts on every state over every test algebra. -/
theorem result_edge (K : Type) [CommRing K] [Algebra ℤ K]
    (s : Selected.SortName (properU false)) (x : Fin 1 → K) :
    (result.edge (⟨false, true, OneEdge.step⟩ : restriction.target.shape.Edge)).val.app K s x = x :=
  contextDiagram_edge_apply K s x

/-- The same presentation has the all-word evaluation square, with the
original supplied indexed path trees. -/
def result_square := restrictEvaluation (R := ℤ) (fun _ => active)
  (fun _ => restriction) properOriginalContextInput

/-- Specialize the syntax square of that presentation to reduction modulo two. -/
def reduction_square := restrictWordsChange (fun _ => active) (fun _ => restriction)
  properOriginalContextInput (Algebra.ofId ℤ (ZMod 2))

/-- Both stages of Theorem 8.6 on the same proper context. The source still
contains the observation equation whose support fails in the target. -/
def combinedSquare := selectAndRestrictEvaluation (R := ℤ)
  (fun _ : Discrete PUnit.{1} => pair) _ (fun _ _ => {false})
  (fun _ => restriction) properOriginalContextInput

end SHIGURE.ConstrainedChanges.ArithmeticContextExample
