import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixEvaluation

/-! # Translation on each selected matrix arrow

## Implementation notes

The index projection detects even arrows invisible on every column.
Use the component over the identity from the actual regluing.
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


/-- Theorem 8.6. The comparison on the selected matrices. -/
def selectArrow (X Y : Σ i, RecordedCandidate D i) (a : RecordedMatrixHom J₀ D X Y) :
    RecordedMatrixHom J₁ D₁ (selectRecorded L d K X) (selectRecorded L d K Y) :=
  letI := R₀
  letI := R₁
  (selectMatrices L J d K).map (show X ⟶ Y from a)

/-- Theorem 8.6. The same square on the original marked comparisons. -/
theorem selectArrow_square (X Y : Σ i, RecordedCandidate D i)
    (a : RecordedMatrixHom J₀ D X Y) :
    letI := G
    letI := H
    letI := R₀
    letI := R₁
    let b : selectRecorded L d K X ⟶ selectRecorded L d K Y := selectArrow L J d K X Y a
    (E₁).functor.map b ≫ (selectRecordedIso L J d K Y).val.hom =
      (selectRecordedIso L J d K X).val.hom ≫
        (selectLocus L J d K).map ((E₀).functor.map (show X ⟶ Y from a)) := by
  letI := G
  letI := H
  letI := R₀
  letI := R₁
  exact (selectMatricesSquare L J d K).hom.naturality (show X ⟶ Y from a)

end SHIGURE.ConstrainedChanges.DiagramLaws
