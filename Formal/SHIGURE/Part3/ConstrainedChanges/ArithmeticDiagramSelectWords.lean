import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelectionChange
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-! # Selecting arithmetic Laws on the indexed syntax of Theorem 8.6

## Implementation notes

For a change of Law names the coefficient variables and the matrix
coordinates stay fixed. We use the normal form equivalence of Theorem
8.6, where equal arrays represent the same polynomial. For the subsequent
change of primitive declarations, `restrictWords` uses the original typed
tree substitution on the smaller signature.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialSupportedTerminals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)
  {S : Type u} [CommRing S] [Algebra k S]
  (K : ∀ i v, Set ((L i).Name v))

/-- Select the names on complete syntax words through their normal forms,
retaining all original native comparisons. -/
def selectWords :
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    SyntaxGroupoid (indexedDiagramPresentation (fun i => (L i).compile) R) ⥤
      SyntaxGroupoid (indexedDiagramPresentation (fun i => ((L i).select (K i)).compile) R) := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
    indexedSelectFunctor (R := R) L T K ⋙
      (indexedDiagramEvaluationEquivalence (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)).inverse

/-- The counit identifies the evaluation of each selected word with the
corresponding native comparison, naturally on all endpoints. -/
def selectWordsEvaluation :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      indexedSelectFunctor (R := R) L T K ≅
    selectWords (R := R) L T K ⋙
      indexedDiagramEvaluation (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  let F := indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T)
  let G := indexedSelectFunctor (R := R) L T K
  let E := indexedDiagramEvaluationEquivalence (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact (Functor.rightUnitor (F ⋙ G)).symm ≪≫
    Functor.isoWhiskerLeft (F ⋙ G) E.counitIso.symm ≪≫
    (Functor.associator (F ⋙ G) E.inverse E.functor).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator F G E.inverse) E.functor

end SHIGURE.ConstrainedChanges.DiagramLaws
