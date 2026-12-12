import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # Changing the objects of the independent marked groupoid

## Implementation notes

This step of Theorem 8.6 is internal to the semantic side. The same
whole natural isomorphism, index arrow and named equations can be
read on any family presenting each independent object. In particular
the family may carry the actual local arrays and their inverse entries.
-/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    {O : I → Type w}
    (F : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})

/-- Read the original objects of Definition 8.5 before imposing the extra locus. -/
private abbrev original (i : I) (A : {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) := A

local notation "G" => independentMarkedGroupoid J (original (P := P) (T := T))
local notation "H" => independentMarkedGroupoid J F

/-- In Theorem 8.6 the semantic comparison on any presentation uses
the original translation arrow and all named equations of Definition 8.5. -/
def readMarkedFunctor :
    @CategoryTheory.Functor (Σ i, O i) (H).toCategory
      (Σ i, {B : IndependentMarkedDiagram (P i) T // B.OriginalRelations}) (G).toCategory := by
  letI := H
  letI := G
  exact {
    obj := fun X => ⟨X.1, F X.1 X.2⟩
    map := fun f => ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- For Theorem 8.6 moving semantic arrows along the chosen object
family is reversible since the comparisons use exactly the original pins. -/
def readMarkedFullyFaithful :
    letI := H
    letI := G
    (readMarkedFunctor J F).FullyFaithful := by
  letI := H
  letI := G
  exact {
    preimage := fun f => ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩
    map_preimage := fun _ => rfl
    preimage_map := fun _ => rfl }

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
