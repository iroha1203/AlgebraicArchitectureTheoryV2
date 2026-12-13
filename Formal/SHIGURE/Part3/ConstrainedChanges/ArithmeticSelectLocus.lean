import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticFramesSelect
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticPutMarked

/-! # Selecting names in independent marked diagrams over every translation

## Implementation notes

Inside each original groupoid retain the index morphism and all
the original named comparisons. Choosing a quasi-inverse for a
full subcategory would only recover the objects up to isomorphism.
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

/-- Theorem 8.6. Forget the unselected equations without changing
the underlying independent diagram or any of its marks. -/
def selectLocus :
    letI := G
    letI := H
    (src).FullSubcategory ⥤ (dst).FullSubcategory := by
  letI := G
  letI := H
  letI := independentLawfulGroupoid J T
  exact (dst).lift ((src).ι ⋙ readMarked L J ⋙ putMarked M J)
    (fun X => (L X.obj.1).select_admits (K X.obj.1) (d X.obj.1) X.obj.2.val X.property)

end SHIGURE.ConstrainedChanges.DiagramLaws
