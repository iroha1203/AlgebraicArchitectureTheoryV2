import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectRead
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectFramed

/-! # Reading a selected word in the original diagram category

## Implementation notes

Whisker the evaluation comparison with the inclusion and forget
the compiled equations. The equality on all original objects and
arrows is established separately from regluing.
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
local notation "src" => markedAtlasLocus J₀ D
local notation "dst" => markedAtlasLocus J₁ D₁

/-- Theorem 8.6. Reading the selected expressions and comparisons
recovers the same independent diagram up to natural isomorphism. -/
def selectSheafSquare :
    letI := independentLawfulGroupoid J T
    letI := G
    letI := H
    (selectFramed L J d K ⋙ (framedSyntaxEquivalence J₁ D₁).functor) ⋙
        (dst).ι ⋙ readMarked M J ≅
      (framedSyntaxEquivalence J₀ D).functor ⋙ (src).ι ⋙ readMarked L J := by
  letI := independentLawfulGroupoid J T
  letI := G
  letI := H
  exact Functor.isoWhiskerRight (selectFramedSquare L J d K) ((dst).ι ⋙ readMarked M J) ≪≫
    Functor.isoWhiskerLeft (framedSyntaxEquivalence J₀ D).functor
      (eqToIso (selectRead L J d K))

end SHIGURE.ConstrainedChanges.DiagramLaws
