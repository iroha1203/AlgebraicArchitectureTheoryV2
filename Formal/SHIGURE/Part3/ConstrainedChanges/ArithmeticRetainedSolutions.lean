import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticRetainedRead
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedWordStrictComparison

/-! # Restricting conditional words with the original arithmetic Laws

## Implementation notes

The exterior diagram in Construction 8.8 supplies the fixed realization.
Requiring it to satisfy the extra coefficient equations would impose a
new admission test. Both evaluations are taken on the full endpoint
fibers of the coefficient presentations. The original sheaf objects and
comparisons are recovered by retainedLocusRead and retainedExecution.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution
open PolynomialSupportedTerminals

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (D : ∀ i, (L i).Restriction (U i)) (A : IndexedContextInput P S same J U)
  {l : I} (Z : IndependentLawfulObjects (P := P) T l)
  (edge : S.Edge) (side : EndpointChoice)

local notation "J₀" => index L J
local notation "decl" => fun i => labels (L i) (d i)
local notation "v₀" => markedIndexedEndpointVertex edge side

variable (support : IndexedEndpointQuotientSupport P S same J U A l (markedIndexedEndpointVertex edge side))
  {E E' : Type*} (r : E → E') (V : Set E) (V' : Set E')
  (keep : ∀ x, x ∈ V → r x ∈ V')

/-- Corollary 8.9 on the retained declarations. Given the target
evaluation and the naturality of the prescribed values, the actual
restriction of words recovers the restricted independent solution.
The support hypotheses are all on the original declarations. -/
def arithmeticRetainedSolutionComparison :=
  retainedWordSolutionComparison (P := fun i => (L i).compile) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) J₀ (contextInput L A) decl
    (markedExterior L Z) v₀
    ((endpointSupport_iff L J A l v₀).mpr support) r V V' keep

/-- The same comparison of Corollary 8.9 after both routes apply
the two stages of strict restoration at the selected end of the edge.
The target value condition is pulled back along that restoration. -/
def arithmeticRetainedStrictComparison :=
  retainedWordStrictComparison (P := fun i => (L i).compile) U
    (fun i => (L i).pathTrees (D i).trees)
    (fun i => (L i).pathClosed (U i) (D i).trees (D i).closed)
    (fun i => (D i).fixedSorts) (fun i => (D i).fixedTotals) (fun i => (D i).fixedQuantities)
    (fun i => (L i).extraSupport (U i) (D i).extra (D i).keep)
    (fun i => (D i).unitSupport) J₀ (contextInput L A) decl
    (markedExterior L Z) edge side
    ((endpointSupport_iff L J A l v₀).mpr support) r V V' keep

end SHIGURE.ConstrainedChanges.DiagramLaws
