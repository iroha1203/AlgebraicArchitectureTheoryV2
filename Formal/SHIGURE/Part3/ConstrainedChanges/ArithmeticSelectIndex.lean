import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectArrow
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


/-- Every comparison keeps its original translation, including loops. -/
theorem selectArrow_index (X Y : Σ i, RecordedCandidate D i)
    (a : RecordedMatrixHom J₀ D X Y) : (selectArrow L J d K X Y a).1 = a.1 := by
  letI := G
  letI := H
  letI := R₀
  letI := R₁
  let b := selectArrow L J d K X Y a
  have natural := selectArrow_square L J d K X Y a
  let source := (E₁).functor.obj (selectRecorded L d K X)
  let dest := (selectLocus L J d K).obj ((E₀).functor.obj Y)
  have eqn := congrArg (fun h : source ⟶ dest => h.hom.val.index) natural
  have lhs := recordedMatrixLocus_index J₁ D₁ (selectRecorded L d K X) (selectRecorded L d K Y) b
  have rhs := recordedMatrixLocus_index J₀ D X Y a
  refine lhs.symm.trans (Eq.trans ?_ rhs)
  exact markedIndex_of_square eqn (selectRecordedIso L J d K X).property
    (selectRecordedIso L J d K Y).property

end SHIGURE.ConstrainedChanges.DiagramLaws
