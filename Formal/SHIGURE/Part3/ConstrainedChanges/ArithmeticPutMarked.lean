import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSyntaxSheaf

/-! # Put the original diagram in the coefficient presentation

## Implementation notes

The inverse to reading the underlying data acts before admission.
Rebuilding it by a choice of representatives would not retain the
given index and marks of Definition 8.5.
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

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid (index L J) T

/-- Keep each original comparison and every pin while changing just
the list of equations to be tested subsequently. -/
def putMarked :
    letI := G
    letI := H
    (Σ i, IndependentLawfulObjects (P := P) T i) ⥤
      (Σ i, IndependentLawfulObjects (P := fun i => (L i).compile) T i) := by
  letI := G
  letI := H
  exact {
    obj := fun X => ⟨X.1, (L X.1).mark X.2.val, X.2.property⟩
    map := fun f => ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

end SHIGURE.ConstrainedChanges.DiagramLaws
