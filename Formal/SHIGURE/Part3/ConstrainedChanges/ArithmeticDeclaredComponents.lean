import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDeclaredSolutions

/-! # Coherent arithmetic solutions over one prescribed realization

## Implementation notes

Use the actual family over the coefficient declarations of Theorem 8.6.
Each compiled object is independently admissible by the atlas criterion.
Selecting new endpoints at each test algebra would lose the comparison
with the original fixed realization in Construction 8.8.
-/

universe u s
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)

open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {R : Type u} [CommRing R] (p : Spec (.of R) ⟶ Spec (.of k))
  (d : ∀ i, OriginalExtraCoordinates (P i) (Over.mk p))
  (edge : S.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics (Spec (.of R)))))
  (E : CommAlgCat.{u} R ⥤ Type s) (V : Subfunctor E)

local notation "D" => fun i => labels (L i) (d i)
local notation "J₀" => index L J
local notation "tests" => declaredAlgebraTests p D

variable (ev : FamilyComparison (locusEndpointFamily (index L J)
  (declaredAlgebraTests p (fun i => (L i).labels (d i))) edge side a)
  (discreteValueFamily E))

/-- Each component is an equivalence on the whole solution groupoid. -/
theorem arithmeticSolutionStrong_equivalence (X : CommAlgCat.{u} R) :
    ((arithmeticSolutionStrong L J p d edge side a E V ev).app ⟨X⟩).toFunctor.IsEquivalence :=
  declaredSolutionStrong_equivalence J₀ p D edge side a E V ev X

/-- Read the actual conditional words through the coherent comparison. -/
theorem arithmeticSolutionStrong_component (X : CommAlgCat.{u} R) :
    AsSmall.up ⋙ ((arithmeticSolutionStrong L J p d edge side a E V ev).app ⟨X⟩).toFunctor ⋙
      AsSmall.down = (testSolutionEvaluation J₀ tests edge side a E V ev).app X :=
  declaredSolutionStrong_component J₀ p D edge side a E V ev X

end SHIGURE.ConstrainedChanges.DiagramLaws
