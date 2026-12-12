import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePositiveExtraDiagram
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignSwapMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonMatrixExamples

/-! # A comparison between distinct translation indices

## Implementation notes

Keep the diagram constant and change just the index. Thus all
of its geometric comparisons, including the named pins, are
identities. Changing the prescription independently is detectable.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open IndependentMarkedDiagram PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PolynomialIndexedMixedIndex

/-- Use the two connected indices of Definition 8.5 to
compare records with distinct translation labels. -/
local instance : Groupoid.{0} Bool := twoIndexGroupoid

local notation "J" => constantOriginalDiagramIndex twoSignSpec Bool
local notation "G" => independentLawfulGroupoid J integral
local notation "O" => (Σ i : Bool, IndependentLawfulObjects (P := fun _ => twoSignSpec) integral i)

/-- Use the same original nonlinear diagram at two distinct indices. -/
def signIndexedObject (i : Bool) : O := ⟨i, twoSignDiagram, twoSignRelations⟩

/-- Definition 8.5. An actual comparison from the first index
to the second, with the original geometric component. -/
def signCrossIndex :
    letI := G
    signIndexedObject false ⟶ signIndexedObject true := by
  letI := G
  let read := readIndependentLawfulObjects (P := fun _ : Bool => twoSignSpec) integral
  let rows := ofIndependentDiagrams (alignment := fun _ : Bool => rfl) read
  let m := Comparison.refl (N := rows) (T := (J).theory) (signIndexedObject false)
  let p : false ⟶ true := ⟨𝟙 _⟩
  exact ⟨⟨p, m.whole, m.vertex_base⟩,
    PreservesNamedPins.refl (N := rows) (T := (J).theory)
      (marks := independentNamedPins J read) (signIndexedObject false)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
