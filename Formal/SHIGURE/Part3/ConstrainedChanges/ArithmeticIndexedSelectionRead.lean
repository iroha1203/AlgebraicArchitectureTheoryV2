import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticIndexedSelection

/-! # Reading the original data after forgetting Laws -/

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

/-- Reading the original diagrams after selection yields exactly the same
functor, including the index, vertex isomorphisms and all marking conditions. -/
theorem indexedSelectFunctor_read :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (S i)).compile) Q same
      (index (fun i => (L i).select (S i)) T)
    indexedSelectFunctor (R := R) L T S ⋙ indexedRead (R := R) (fun i => (L i).select (S i)) T ⋙
      (indexedModels (R := R) (fun i => (L i).select (S i)) T).ι =
        indexedRead (R := R) L T ⋙ (indexedModels (R := R) L T).ι := rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
