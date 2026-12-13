import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedSquare

/-! # Coefficient naturality on the indexed arithmetic Hpoly syntax -/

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

/-- The same natural isomorphism for arbitrary coefficient changes now
evaluates every cross-index syntax word into the original independent
models satisfying the vertex Laws. -/
def indexedEvaluationChange (b : R →ₐ[k] S) :
    letI := indexedSemanticGroupoid (R := R) P Q same T
    letI := indexedSemanticGroupoid (R := S) P Q same T
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
    (indexedEvaluation (R := R) L T).functor ⋙ indexedChange L T b ≅
      indexedDiagramSyntaxCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b ⋙
        (indexedEvaluation (R := S) L T).functor := by
  letI := indexedSemanticGroupoid (R := R) P Q same T
  letI := indexedSemanticGroupoid (R := S) P Q same T
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := S) (fun i => (L i).compile) Q same (index L T)
  let F := indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T)
  let G := indexedDiagramEvaluation (R := S) (fun i => (L i).compile) Q same (index L T)
  let W := indexedDiagramSyntaxCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b
  let A := indexedRead (R := R) L T
  let B := indexedRead (R := S) L T
  let H := indexedChange L T b
  let K := indexedSemanticCoefficientFunctor (fun i => (L i).compile) Q same (index L T) b
  change (F ⋙ A) ⋙ H ≅ W ⋙ G ⋙ B
  exact Functor.associator F A H ≪≫
    Functor.isoWhiskerLeft F (indexedReadChange L T b) ≪≫
    (Functor.associator F K B).symm ≪≫
    Functor.isoWhiskerRight
      (indexedDiagramNativeCoefficientEvaluationIso (fun i => (L i).compile) Q same
        (index L T) b) B ≪≫
    Functor.associator W G B

end SHIGURE.ConstrainedChanges.DiagramLaws
