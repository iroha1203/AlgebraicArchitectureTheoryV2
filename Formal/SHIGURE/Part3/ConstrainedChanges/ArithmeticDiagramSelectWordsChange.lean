import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelectWords

/-! # Coefficient transport of the original Law selection on syntax words -/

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

/-- Arbitrary coefficients commute with forgetting Law names on the
entire indexed syntax. Reflection uses the established all-Hom equivalence. -/
def selectWordsChange (b : R →ₐ[k] S) :
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedCandidateGroupoid (R := S) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    selectWords (R := R) L T K ⋙
      indexedDiagramSyntaxCoefficientFunctor (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) b ≅
    indexedDiagramSyntaxCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
      selectWords (R := S) L T K := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedSemanticGroupoid (R := S) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := S) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  let E₀ := indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T)
  let E₁ := indexedDiagramEvaluation (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  let E₂ := indexedDiagramEvaluation (R := S) (fun i => (L i).compile) Q same (index L T)
  let E₃ := indexedDiagramEvaluation (R := S) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  exact EvaluationSquare.reflectIso E₃
    (indexedDiagramEvaluationFullyFaithful (R := S) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T))
    (EvaluationSquare.imageIso E₀ E₁ E₂ E₃
      (selectWords L T K) (indexedDiagramSyntaxCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b)
      (indexedDiagramSyntaxCoefficientFunctor (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) b) (selectWords L T K)
      (indexedSelectFunctor L T K) (indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b)
      (indexedSemanticCoefficientFunctor (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) b) (indexedSelectFunctor L T K)
      (selectWordsEvaluation L T K)
      (indexedDiagramNativeCoefficientEvaluationIso (fun i => (L i).compile) Q same (index L T) b)
      (indexedDiagramNativeCoefficientEvaluationIso (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T) b)
      (selectWordsEvaluation L T K)
      (selectChange L T K b))

end SHIGURE.ConstrainedChanges.DiagramLaws
