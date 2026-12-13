import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeNative

/-! # Preservation of the edge under arithmetic Law compilation

## Implementation notes

Specialize the shared native edge square with the original
index and all four families of pins. -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge)

local notation "P₀" => (fun i => compile (L i))
local notation "T₀" => index L T
local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "G₀" => indexedSemanticGroupoid (R := S) P₀ Q same T₀
local notation "F" => (ObjectProperty.ι (indexedModels (R := S) L T) ⋙
  FinitePolynomialConditional.edgeReadout (R := S) P Q same T edge)
local notation "F₀" => FinitePolynomialConditional.edgeReadout (R := S) P₀ Q same T₀ edge

/-- Reading an indexed model leaves the actual edge functor unchanged. -/
theorem readEdge_eq :
    letI := G
    letI := G₀
    indexedRead (R := S) L T ⋙ F = F₀ := by
  letI := G
  letI := G₀
  exact (T.nativeData (R := S)).readObjects_edge (fun i => (L i).forget)
    (fun D => (L D.1).Holds D.2) (fun D => (L D.1).forget_holds D.2) edge

end SHIGURE.ConstrainedChanges.DiagramLaws
