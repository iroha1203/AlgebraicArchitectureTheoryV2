import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectSupported

/-! # Retained identification on the supported fiber of Construction 8.8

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

open PolynomialSupportedTerminals CategoryTheory.Limits

variable {l : I} (Z : IndependentLawfulObjects (P := P) T l)
  {U : (i : I) → (v : (P i).shape.Vertex) → DeclarationContext (diagramPresentation (P i) v)}
  (B : ∀ i, ((L i).select (K i)).Restriction (U i)) (A : IndexedContextInput P S same J U)
  (edge : S.Edge) (side : EndpointChoice)
  (support : IndexedEndpointQuotientSupport P S same J U A l (markedIndexedEndpointVertex edge side))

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

/-- First forget unselected names, then restrict declarations in the
independent fiber of Construction 8.8, keeping the same representative. -/
def selectedEndpointRestriction :
    letI := independentLawfulGroupoid small T
    SupportedVertexEndpoint J₀ D (markedExterior L Z) v₀ ⥤ EndpointFiber target fixed₁ :=
  letI := independentLawfulGroupoid small T
  (selectSupported L J d K Z v₀ ⋙ retainedEndpointFunctor
    (P := fun i => compile (select (L i) (K i))) U
    (fun i => pathTrees (select (L i) (K i)) (Restriction.trees (B i)))
    (fun i => pathClosed (select (L i) (K i)) (U i) (Restriction.trees (B i)) (Restriction.closed (B i)))
    (fun i => Restriction.fixedSorts (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedTotals (L := select (L i) (K i)) (B i))
    (fun i => Restriction.fixedQuantities (L := select (L i) (K i)) (B i))
    (fun i => extraSupport (select (L i) (K i)) (U i) (Restriction.extra (B i)) (Restriction.keep (B i)))
    (fun i => Restriction.unitSupport (B i))
    J₁ (contextInput M A) D₁ (markedExterior M Z) v₀
    (Iff.mpr (endpointSupport_iff M J A l v₀) support))

end SHIGURE.ConstrainedChanges.DiagramLaws
