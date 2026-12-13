import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticMarkedRead

/-! # Recovering a comparison between the original marked diagrams

## Implementation notes

Recover the actual marked Hom before bundling full faithfulness. This
keeps the endpoints and the comparison of the pin families explicit
instead of asking type inference to reconstruct them from the bundle.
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

local notation "G" => independentMarkedGroupoid J (fun i (x : {A : IndependentMarkedDiagram (P i) T // IndependentMarkedDiagram.OriginalRelations A}) => x)
local notation "H" => independentMarkedGroupoid (index L J) (fun i (x : {A : IndependentMarkedDiagram (compile (L i)) T // IndependentMarkedDiagram.OriginalRelations A}) => x)

/-- The inverse on each Hom keeps the whole natural isomorphism, index
arrow and pin equations of Definition 8.5 simultaneously. -/
def recoverMarkedHom :
    letI := G
    letI := H
    ∀ {X Y : Σ i, {B : IndependentMarkedDiagram (L i).compile T // B.OriginalRelations}},
    ((readMarked (T := T) L J).obj X ⟶ (readMarked (T := T) L J).obj Y) → (X ⟶ Y) := by
  letI := G
  letI := H
  intro X Y f
  change (⟨X.1, readMarkedObject L X.1 X.2⟩ : Σ i, {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations}) ⟶
    ⟨Y.1, readMarkedObject L Y.1 Y.2⟩ at f
  exact ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩

/-- The full comparison, including all four groups of pins, lifts unchanged. -/
def markedReadFullyFaithful :
    letI := G
    letI := H
    (readMarked (T := T) L J).FullyFaithful := by
  letI := G
  letI := H
  exact {
    preimage := recoverMarkedHom L J
    map_preimage := fun _ => rfl
    preimage_map := fun _ => rfl }

end SHIGURE.ConstrainedChanges.DiagramLaws
