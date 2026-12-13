import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramSelectWords
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestrictionEvaluation

/-! # The two stages of the supported restriction of Theorem 8.6

## Implementation notes

Select equations before restricting their vocabulary. Requiring support
for all the initial Laws would exclude a restriction that drops an
equation together with a primitive it mentions.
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
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (D : ∀ i, ((L i).select (K i)).Restriction (U i))
  (A : IndexedContextInput P Q same T U)

/-- Forget exactly the unselected Law names and substitute on the retained
primitive syntax. Evaluation agrees with the two original native functors
on all diagrams and words between translations. -/
def selectAndRestrictEvaluation :
    letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
    letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
    letI := indexedSemanticGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex (fun i => (L i).select (K i)) D A)
    letI := indexedCandidateGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex (fun i => (L i).select (K i)) D A)
    (selectWords (R := R) L T K ⋙ restrictWords (fun i => (L i).select (K i)) D A R) ⋙
      indexedDiagramEvaluation (R := R) (fun i => (D i).target) Q same
        (targetIndex (fun i => (L i).select (K i)) D A) ≅
    indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T) ⋙
      indexedSelectFunctor (R := R) L T K ⋙ restrictNative (fun i => (L i).select (K i)) D A R := by
  letI := indexedSemanticGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedSemanticGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedCandidateGroupoid (R := R) (fun i => (L i).compile) Q same (index L T)
  letI := indexedCandidateGroupoid (R := R) (fun i => ((L i).select (K i)).compile) Q same (index (fun i => (L i).select (K i)) T)
  letI := indexedSemanticGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex (fun i => (L i).select (K i)) D A)
  letI := indexedCandidateGroupoid (R := R) (fun i => (D i).target) Q same (targetIndex (fun i => (L i).select (K i)) D A)
  let M := (fun i => (L i).select (K i))
  let W := selectWords (R := R) L T K
  let F := restrictWords M D A R
  let N := indexedSelectFunctor (R := R) L T K
  let G := restrictNative M D A R
  let E := indexedDiagramEvaluation (R := R) (fun i => (L i).compile) Q same (index L T)
  let B := indexedDiagramEvaluation (R := R) (fun i => (M i).compile) Q same (index M T)
  let C := indexedDiagramEvaluation (R := R) (fun i => (D i).target) Q same (targetIndex M D A)
  exact Functor.associator W F C ≪≫
    Functor.isoWhiskerLeft W (restrictEvaluation M D A) ≪≫
    (Functor.associator W B G).symm ≪≫
    Functor.isoWhiskerRight (selectWordsEvaluation L T K).symm G ≪≫
    Functor.associator E N G

end SHIGURE.ConstrainedChanges.DiagramLaws
