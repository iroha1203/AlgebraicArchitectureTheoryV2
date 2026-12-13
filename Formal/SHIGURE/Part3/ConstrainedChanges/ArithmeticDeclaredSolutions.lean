import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDeclaredSolutionStrong
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDeclaredStrictRecovery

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

/-- Corollary 8.9 on all coefficient arrows, including nonflat ones.
The comparison includes the given identification as an evaluation input. -/
def arithmeticSolutionStrong :=
  declaredSolutionStrong J₀ p D edge side a E V

/-- The same evaluation is compatible with strictification of the fixed
identification over the original coefficient realization. -/
def arithmeticStrictRecovery :=
  declaredStrictRecovery J₀ p D edge side a E V

end SHIGURE.ConstrainedChanges.DiagramLaws
