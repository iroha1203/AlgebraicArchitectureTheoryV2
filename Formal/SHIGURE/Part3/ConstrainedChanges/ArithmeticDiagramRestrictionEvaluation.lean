import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionFunctors

/-! # Evaluation of supported arithmetic substitution on the full indexed syntax -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  {T : OriginalDiagramIndex P Q same}
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (D : ∀ i, (L i).Restriction (U i)) (A : IndexedContextInput P Q same T U)

/-- Evaluate after substituting on entire syntax words, or restrict the
independent native diagrams and all mixed comparisons after evaluation. -/
def restrictEvaluation :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex L D A)
    restrictWords L D A R ⋙
      indexedDiagramEvaluation (R := R) (fun i => (D i).target) Q same (targetIndex L D A) ≅
    indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      restrictNative L D A R :=
  indexedContextNativeEvaluationIso (R := R) (fun i => (L i).compile) Q same (index L T) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) (contextInput L A)

end SHIGURE.ConstrainedChanges.DiagramLaws
