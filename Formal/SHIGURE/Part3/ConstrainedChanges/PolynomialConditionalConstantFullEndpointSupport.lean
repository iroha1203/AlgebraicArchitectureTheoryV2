import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRetainedEndpointTheory
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAllNamesSupport

/-! # Constant indices with all declarations

## Implementation notes

The representative at a vertex comes from the constant path.
Its two copies agree even when the index arrows are different.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

open PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (I : Type u) [Groupoid.{u} I] (trees : DiagramPathTrees P)

local notation "U" => (fun v => full (diagramPresentation P v))
local notation "J" => constantOriginalDiagramIndex P I
local notation "A" => constantIndexedContextInput P I trees U (allNames_closed P trees)
local notation "raw" => indexedOriginalRepresentative (fun _ : I => P) P.shape
  (fun _ => rfl) J (fun _ => U) A

/-- In the full context of Construction 7.5 the support for
Corollary 8.9 holds without faithfulness of the constant action. -/
theorem constantFullEndpointSupport (l : I) (v : P.shape.Vertex) :
    IndexedEndpointQuotientSupport (fun _ : I => P) P.shape (fun _ => rfl)
      J (fun _ => U) A l v := by
  intro i f g _
  let w : ComparisonWitness (crossDiagramInterpretation (raw f v))
      (crossDiagramInterpretation (raw g v)) := {
    sorts := rfl
    operation := fun _ => ⟨Derivation.refl _, Derivation.refl _⟩
    relation := fun _ => ⟨Derivation.refl _, Derivation.refl _⟩
    partialDomain := fun _ => ⟨Derivation.refl _, Derivation.refl _⟩ }
  exact ⟨⟨w, {
    operation := fun _ _ => ⟨Set.subset_univ _, Set.subset_univ _⟩
    relation := fun _ _ => ⟨Set.subset_univ _, Set.subset_univ _⟩
    partialDomain := fun _ _ => ⟨Set.subset_univ _, Set.subset_univ _⟩ }⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
