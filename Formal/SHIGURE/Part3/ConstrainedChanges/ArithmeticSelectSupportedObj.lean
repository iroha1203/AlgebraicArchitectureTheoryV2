import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticRetainedRead
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectedRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedWordStrictComparison

/-! # Selecting the supported objects on the supported fiber of Construction 8.8

## Implementation notes

Retain the original representative and identification before restricting
declarations. The forgotten names have no support obligation.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram PolynomialCandidateIndexedExecution

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
  (L : ∀ i, DiagramLaws (P i)) (J : OriginalDiagramIndex P S same)
  (d : ∀ i, OriginalExtraCoordinates (P i) T)
  (K : ∀ i v, Set ((L i).Name v))

local notation "M" => fun i => select (L i) (K i)
local notation "D" => fun i => labels (L i) (d i)
local notation "D₁" => fun i => labels (select (L i) (K i)) (d i)
local notation "J₀" => index L J
local notation "J₁" => index M J
local notation "G" => independentLawfulGroupoid J₀ T
local notation "H" => independentLawfulGroupoid J₁ T

open PolynomialSupportedTerminals CategoryTheory.Limits

variable {l : I} (Z : IndependentLawfulObjects (P := P) T l) (v : S.Vertex)

local notation "src" => SupportedVertexEndpoint J₀ D (markedExterior L Z) v
local notation "dst" => SupportedVertexEndpoint J₁ D₁ (markedExterior M Z) v
local notation "cut" => selectLocus L J d K

/-- Object map for Construction 8.8. Selecting arithmetic Laws preserves the endpoint isomorphism
and the index arrow witnessing its theory component. -/
def selectSupportedObj : src → dst := by
  letI := G
  letI := H
  exact fun x => ⟨⟨(cut).obj x.1.fst, x.1.snd, x.1.iso⟩, x.2⟩

end SHIGURE.ConstrainedChanges.DiagramLaws
