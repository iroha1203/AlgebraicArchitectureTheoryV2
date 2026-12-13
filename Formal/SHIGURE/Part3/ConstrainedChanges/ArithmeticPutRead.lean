import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticPutMarked

/-! # Reading back the original comparisons

## Implementation notes

Reading the selected objects forgets only proof fields. All models,
indices and marked comparisons retain their original values.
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

/-- Reading the models back removes only the change of specification. -/
theorem putRead :
    letI := G
    letI := H
    putMarked (T := T) L J ⋙ readMarked L J = 𝟭 _ := by
  letI := G
  letI := H
  rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
