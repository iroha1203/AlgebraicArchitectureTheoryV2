import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticIndexedSelection

/-! # Full faithfulness and the original data after forgetting Laws -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (S : ∀ i v, Set ((L i).Name v))

/-- The Law tests of Definition 8.5 only affect objects. All comparisons
between images lift uniquely, including those over nonidentity translations. -/
def indexedSelectFunctorFullyFaithful :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (S i)).compile) Q same
      (index (fun i => (L i).select (S i)) T)
    (indexedSelectFunctor (R := R) L T S).FullyFaithful :=
  ((index (fun i => (L i).select (S i)) T).nativeData (R := R)).restrictFunctorFullyFaithful
    (selectObject (R := R) L S)

end SHIGURE.ConstrainedChanges.DiagramLaws
