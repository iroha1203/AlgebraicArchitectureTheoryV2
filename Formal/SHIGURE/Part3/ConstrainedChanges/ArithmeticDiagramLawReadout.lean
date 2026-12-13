import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedSquare

/-! # Original indexed diagrams underlying the Law selection square

## Implementation notes

The composite through the full subcategory keeps the original
cross-index comparisons of Definition 8.5. A list of the vertex
models would lose the action of those comparisons.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialIndexedOriginalDiagrams

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same)
  {S : Type u} [CommRing S] [Algebra k S]

/-- Read the entire indexed diagram before imposing the additional Laws. -/
def allData :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    IndexedSemanticDiagram (fun i => (L i).compile) (R := R) ⥤ IndexedSemanticDiagram P (R := R) := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  exact indexedRead L T ⋙ (indexedModels L T).ι

/-- Every comparison between these objects can be read and reconstructed. -/
def allDataFullyFaithful :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    (allData (R := R) L T).FullyFaithful := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  exact (indexedReadFullyFaithful L T).comp (indexedModels L T).fullyFaithfulι

/-- The comparison on the underlying diagrams is the same original
indexed coefficient comparison with its object proof forgotten. -/
def allDataChange (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    allData (R := R) L T ⋙ indexedSemanticCoefficientFunctor P Q same T b ≅
      indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
        allData (R := S) L T := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  exact Functor.isoWhiskerRight (indexedReadChange L T b) (indexedModels L T).ι

end SHIGURE.ConstrainedChanges.DiagramLaws
