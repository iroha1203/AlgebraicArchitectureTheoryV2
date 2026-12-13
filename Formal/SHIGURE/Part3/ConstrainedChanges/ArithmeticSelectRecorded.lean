import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedIndexTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectCandidate
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectLocus

/-! # A selected candidate at the original index with its given chart comparison

## Implementation notes

The comparison of Theorem 8.6 comes from evaluating the specified
frames. A witness of essential surjectivity alone would not prescribe
either this chart cover or the base of the comparison arrow.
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

/-- Select the given names on each original chart while retaining
the translation index of Definition 8.5. -/
def selectRecorded (X : Σ i, RecordedCandidate D i) :
    Σ i, RecordedCandidate D₁ i :=
  ⟨X.1, (L X.1).selectCandidate (K X.1) X.2.1,
    (L X.1).selectRecords (K X.1) (d X.1) X.2.1 X.2.2⟩

/-- Evaluation of the specified extraction uses the comparison over
the identity of the given translation index. -/
def selectRecordedIso (X : Σ i, RecordedCandidate D i) :
    letI := G
    letI := H
    letI := R₀
    letI := R₁
    {e : (E₁).functor.obj (selectRecorded L d K X) ≅
      (selectLocus L J d K).obj ((E₀).functor.obj X) //
      e.hom.hom.val.index = 𝟙 X.1} := by
  letI := G
  letI := H
  letI := R₀
  letI := R₁
  let i := X.1
  let C := X.2.1
  let e := evaluatedMarkedIso J₁ i
    (((L i).select (K i)).mark ((L i).unmark C.evaluate.val))
    C.evaluate.property C.U (fun r => (L i).moveFrame (K i) _ (C.recordedTests r))
  exact liftMarkedIndex J₁ D₁ ((E₁).functor.obj (selectRecorded L d K X))
    ((selectLocus L J d K).obj ((E₀).functor.obj X)) (𝟙 X.1) e

end SHIGURE.ConstrainedChanges.DiagramLaws
