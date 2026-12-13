import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestSolutionRead
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAlignedEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDeclaredStrictRecovery

/-! # Pseudonatural conditional evaluation on all test algebras

## Implementation notes

Use a single ground morphism, the original sections and the
model over the coefficient ring. The evaluation may depend on
the fixed identification. Its pointwise comparison uses the
same given coefficient actions on all generated expressions.
-/

universe u s
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same)

open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {R : Type u} [CommRing R] (p : Spec (.of R) ⟶ Spec (.of k))
    (decl : ∀ i, OriginalExtraCoordinates (P i) (Over.mk p))
    (edge : S.Edge) (side : EndpointChoice)
    (a : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R)))))
    (E : CommAlgCat.{u} R ⥤ Type s) (V : Subfunctor E)

local notation "A" => declaredAlgebraTests p decl

variable (ev : FamilyComparison (locusEndpointFamily J (declaredAlgebraTests p decl) edge side a)
  (discreteValueFamily E))
local notation "compareSol" => testSolutionEvaluation J A edge side a E V ev

/-- Corollary 8.9. The conditional comparison over all algebras,
as a strong transformation after canonical universe alignment. -/
def declaredSolutionStrong :=
  (compareSol).asSmallStrong

/-- Corollary 8.9. Every component of this comparison is an
equivalence on all objects and all arrows of (8.1). -/
theorem declaredSolutionStrong_equivalence (X : CommAlgCat.{u} R) :
    ((declaredSolutionStrong J p decl edge side a E V ev).app ⟨X⟩).toFunctor.IsEquivalence :=
  alignedEvaluationEquivalence (compareSol) X
    (testSolution_isEquivalence J A edge side a E V ev X)

/-- Reading the comparison in the original universes restores
the evaluation on the actual conditional words of Theorem 8.6. -/
theorem declaredSolutionStrong_component (X : CommAlgCat.{u} R) :
    AsSmall.up ⋙ ((declaredSolutionStrong J p decl edge side a E V ev).app ⟨X⟩).toFunctor ⋙
      AsSmall.down = (compareSol).app X :=
  (compareSol).asSmallStrong_component X

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
