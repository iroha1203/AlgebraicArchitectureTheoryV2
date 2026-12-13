import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticAtlasAdmission
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndex
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixLocus

/-! # Reading independent marked models with all their original comparisons

## Implementation notes

Use the whole comparison of Definition 8.5 over the given translation.
Reading just the vertex isomorphisms would omit the named marks.
The object tests for Theorem 8.6 are imposed separately.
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

/-- Return the original diagram and its actual relation proofs. -/
def readMarkedObject (i : I)
    (X : {B : IndependentMarkedDiagram (L i).compile T // B.OriginalRelations}) :
    {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations} :=
  ⟨(L i).unmark X.val, X.property⟩

/-- Read every original object and the entire index and marked comparison. -/
def readMarked :
    letI := G
    letI := H
    (Σ i, {B : IndependentMarkedDiagram (L i).compile T // B.OriginalRelations}) ⥤
      (Σ i, {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations}) := by
  letI := G
  letI := H
  exact {
    obj := fun X => ⟨X.1, readMarkedObject L X.1 X.2⟩
    map := fun f => ⟨⟨f.val.index, f.val.whole, f.val.vertex_base⟩, f.property⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

end SHIGURE.ConstrainedChanges.DiagramLaws
