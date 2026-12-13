import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectRecorded
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedRestoration

/-! # Law selection on the actual matrix groupoids

## Implementation notes

Use the Hom bijection at the prescribed selected charts of Definition 8.5.
The governing comparison is the explicit evaluation of those charts.
An arbitrary inverse to evaluation would not keep the same presentations.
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

local notation "R₀" => recordedMatrixGroupoid J₀ D
local notation "R₁" => recordedMatrixGroupoid J₁ D₁
local notation "E₀" => recordedMatrixLocusEquivalence J₀ D
local notation "E₁" => recordedMatrixLocusEquivalence J₁ D₁

/-- Theorem 8.6. Apply name selection to all the recorded diagrams and
their full matrix comparisons over the original translations. -/
def selectMatrices :
    letI := R₀
    letI := R₁
    (Σ i, RecordedCandidate D i) ⥤ (Σ i, RecordedCandidate D₁ i) := by
  letI := G
  letI := H
  letI := R₀
  letI := R₁
  exact liftRecordedObjects E₁ ((E₀).functor ⋙ selectLocus L J d K)
    (selectRecorded L d K) (fun X => (selectRecordedIso L J d K X).val)

/-- The chosen chart comparison is natural for every matrix arrow. -/
def selectMatricesSquare :
    letI := G
    letI := H
    letI := R₀
    letI := R₁
    selectMatrices L J d K ⋙ (E₁).functor ≅ (E₀).functor ⋙ selectLocus L J d K := by
  letI := G
  letI := H
  letI := R₀
  letI := R₁
  exact liftRecordedObjectsIso E₁ ((E₀).functor ⋙ selectLocus L J d K)
    (selectRecorded L d K) (fun X => (selectRecordedIso L J d K X).val)

end SHIGURE.ConstrainedChanges.DiagramLaws
