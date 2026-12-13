import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusEndpointRead

/-! # The endpoint functor for supported identifications

## Implementation notes

Read the vertex of the independent quotient diagram before
restricting the external identification. Each edge end uses
this very functor on objects and all arrows.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open AlgebraicGeometry PolynomialCandidateIndependent IndependentMarkedDiagram

open PolynomialCandidateIndexedExecution PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} {P : I → PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))}
  [Groupoid.{u} I] {S : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = S}
  (J : OriginalDiagramIndex P S same) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

open RealizationFamilies

local notation "G" => independentLawfulGroupoid J T
local notation "D" => TotalCategory (sheafPolynomialDiagramSemantics T.left)
local notation "gate" => markedAtlasLocus J decl

/-- Construction 8.8. The original fixed-endpoint functor on
the independent marked locus at a specified vertex. -/
def originalEndpointAt (v : S.Vertex) :
    letI := G
    (gate).FullSubcategory ⥤ ModelGroupoid D := by
  letI := G
  let w := (Quotient.functor S.NamedRelation).obj v
  exact (gate).ι ⋙ originalRead J ⋙ CategoryTheory.Prod.snd I (Core (S.Execution ⥤ D)) ⋙
    ((evaluation S.Execution D).obj w).core

/-- Corollary 8.9. The same fixed-endpoint construction applies
at either end of the original selected edge. -/
theorem originalEndpointAt_edge (edge : S.Edge) (side : EndpointChoice) :
    letI := G
    originalEndpointAt J decl (markedIndexedEndpointVertex edge side) =
      gatedIndependentIndexedEdge J T gate edge ⋙ side.functor _ := by
  letI := G
  exact (locusEndpoint_read J decl edge side).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
