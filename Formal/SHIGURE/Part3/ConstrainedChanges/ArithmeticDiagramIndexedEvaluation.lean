import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedFunctor

/-! # Indexed Hpoly evaluation for all vertex Laws of Definition 6.1 -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)

/-- Every indexed diagram satisfying its vertex tests lifts at its own index. -/
def indexedEquivalence :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    IndexedSemanticDiagram (fun i => (L i).compile) (R := R) ≌
      (indexedModels (R := R) L T).FullSubcategory := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  let F := indexedRead (R := R) L T
  let FF := indexedReadFullyFaithful (R := R) L T
  letI : F.IsEquivalence := {
    full := FF.full
    faithful := FF.faithful
    essSurj := ⟨fun D =>
      ⟨⟨D.obj.1, (L D.obj.1).pack D.obj.2 D.property⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact F.asEquivalence

/-- All syntax words and cross-index comparisons evaluate in the original
groupoid cut out by the vertex tests, without imposing a new comparison. -/
def indexedEvaluation :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    SyntaxGroupoid (indexedDiagramPresentation (fun i => (L i).compile) R) ≌
      (indexedModels (R := R) L T).FullSubcategory := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  exact (indexedDiagramEvaluationEquivalence (fun i => (L i).compile) Q same
    (index L T)).trans (indexedEquivalence L T)

end SHIGURE.ConstrainedChanges.DiagramLaws
