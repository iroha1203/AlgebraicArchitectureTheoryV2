import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectedSolutions

/-! # Strict solution comparison on the supported fiber of Construction 8.8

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

variable {l : I} (Z : IndependentLawfulObjects (P := P) T l)
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (B : ∀ i, ((L i).select (K i)).Restriction (U i)) (A : IndexedContextInput P S same J U)
  (edge : S.Edge) (side : EndpointChoice)
  (support : IndexedEndpointQuotientSupport P S same J U A l (markedIndexedEndpointVertex edge side))
  {E E' : Type*} (r : E → E') (V : Set E) (V' : Set E')
  (keep : ∀ x, x ∈ V → r x ∈ V')

local notation "v₀" => markedIndexedEndpointVertex edge side

local notation "small" => indexedContextOriginalDiagramIndex (fun i => compile (select (L i) (K i)))
    S same J₁ U
    (fun i => pathTrees (select (L i) (K i)) (Restriction.trees (B i)))
    (fun i => pathClosed (select (L i) (K i)) (U i) (Restriction.trees (B i)) (Restriction.closed (B i)))
    (fun i => Restriction.fixedSorts (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedTotals (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedQuantities (L := select (L i) (K i)) (B i))
    (fun i => extraSupport (select (L i) (K i)) (U i) (Restriction.extra (B i)) (Restriction.keep (B i)))
    (fun i => Restriction.unitSupport (B i)) (contextInput M A)
local notation "smallDecl" => restrictedDeclarations (P := fun i => compile (select (L i) (K i))) U
    (fun i => pathTrees (select (L i) (K i)) (Restriction.trees (B i)))
    (fun i => pathClosed (select (L i) (K i)) (U i) (Restriction.trees (B i)) (Restriction.closed (B i)))
    (fun i => Restriction.fixedSorts (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedTotals (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedQuantities (L := select (L i) (K i)) (B i))
    (fun i => extraSupport (select (L i) (K i)) (U i) (Restriction.extra (B i)) (Restriction.keep (B i)))
    (fun i => Restriction.unitSupport (B i)) D₁
local notation "endpoint" => originalEndpointAt J₀ D v₀
local notation "fixed" => vertexRealization (same := same) Z v₀
local notation "target" => originalEndpointAt small smallDecl v₀
local notation "exterior₁" => restrictedLawfulObject (P := fun i => compile (select (L i) (K i))) U
    (fun i => pathTrees (select (L i) (K i)) (Restriction.trees (B i)))
    (fun i => pathClosed (select (L i) (K i)) (U i) (Restriction.trees (B i)) (Restriction.closed (B i)))
    (fun i => Restriction.fixedSorts (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedTotals (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedQuantities (L := select (L i) (K i)) (B i))
    (fun i => extraSupport (select (L i) (K i)) (U i) (Restriction.extra (B i)) (Restriction.keep (B i)))
    (fun i => Restriction.unitSupport (B i)) l (markedExterior M Z)
local notation "fixed₁" => vertexRealization (P := fun i => Restriction.target (B i)) (same := same) exterior₁ v₀
local notation "start" => supportedEndpointForget J₀ D (markedExterior L Z) v₀
local notation "finish" => selectedEndpointRestriction L J d K Z B A edge side support
local notation "value" => Discrete.functor (fun x : E => Discrete.mk (r x))

/-- Corollary 8.9 for the original source words. Only the chosen Laws
must be supported. Display both routes in the strict target. -/
def selectedStrictComparison :=
  letI := G
  letI := H
  letI := independentLawfulGroupoid small T
  fun (ev : EndpointFiber endpoint fixed ⥤ Discrete E)
      (ev' : EndpointFiber target fixed₁ ⥤ Discrete E')
      (h : finish ⋙ ev' ≅ (start ⋙ ev) ⋙ value) =>
    Functor.isoWhiskerRight
      (selectedSolutionComparison L J d K Z B A edge side support E E' ev ev' r V V' keep h)
      (strictVertexSolutions small smallDecl edge side fixed₁ ev' V').inverse

end SHIGURE.ConstrainedChanges.DiagramLaws
