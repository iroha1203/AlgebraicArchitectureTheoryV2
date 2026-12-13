import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectMatrices
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuotedChange

/-! # Selection on all the local words of Definition 8.5

## Implementation notes

Quote on the same cover and recover the chosen array by equality.
The natural comparison uses the Hom bijection on the selected locus.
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


local notation "norm" => framedNormalForm J₀ D
local notation "restore" => framedRestoration J₁ D₁

/-- Retain the chosen Law names on words and their comparisons. -/
def selectFramed : FramedSyntax J₀ D ⥤ FramedSyntax J₁ D₁ :=
  letI := R₀
  letI := R₁
  quotedChange (norm ⋙ selectMatrices L J d K) restore

/-- Theorem 8.6. The object in normal form is exactly the selected
array, including the translation index and inverse records. -/
theorem selectFramed_obj (x : FramedSyntax J₀ D) :
    letI := R₀
    letI := R₁
    (framedNormalForm J₁ D₁).obj ((selectFramed L J d K).obj x) =
      selectRecorded L d K ((norm).obj x) :=
  letI := R₀
  letI := R₁
  framedRestoration_obj J₁ D₁ ((selectMatrices L J d K).obj ((norm).obj x))

/-- Theorem 8.6. Evaluation commutes with Law selection on all arrows. -/
def selectFramedSquare :
    letI := G
    letI := H
    selectFramed L J d K ⋙ (framedSyntaxEquivalence J₁ D₁).functor ≅
      (framedSyntaxEquivalence J₀ D).functor ⋙ selectLocus L J d K := by
  letI := G
  letI := H
  letI := R₀
  letI := R₁
  exact quotedChangeSquare (norm ⋙ selectMatrices L J d K) restore
    (framedNormalForm J₁ D₁) (framedRestorationIso J₁ D₁) (E₁).functor
    (norm ⋙ (E₀).functor ⋙ selectLocus L J d K)
    (Functor.isoWhiskerLeft norm (selectMatricesSquare L J d K))

end SHIGURE.ConstrainedChanges.DiagramLaws
