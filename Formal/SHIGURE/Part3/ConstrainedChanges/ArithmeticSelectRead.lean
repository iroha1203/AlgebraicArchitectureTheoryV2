import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticPutRead
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSelectLocus

/-! # Law selection on the original sheaf models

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
  (d : ∀ i, OriginalExtraCoordinates (P i) T)
  (K : ∀ i v, Set ((L i).Name v))

local notation "M" => fun i => select (L i) (K i)
local notation "J₀" => index L J
local notation "J₁" => index M J
local notation "G" => independentLawfulGroupoid J₀ T
local notation "H" => independentLawfulGroupoid J₁ T

local notation "A" => markedAtlasLocus J₀ (fun i => labels (L i) (d i))
local notation "B" => markedAtlasLocus J₁ (fun i => labels (select (L i) (K i)) (d i))

/-- Forget a lift to a full subcategory after re-reading the underlying data. -/
private theorem read_lift {A' B' C : Type*} [Category* A'] [Category* B'] [Category* C]
    (p : ObjectProperty A') (q : ObjectProperty B')
    (F : A' ⥤ C) (G' : C ⥤ B') (H' : B' ⥤ C) (h : G' ⋙ H' = 𝟭 C)
    (a : ∀ x, q ((p.ι ⋙ F ⋙ G').obj x)) :
    q.lift (p.ι ⋙ F ⋙ G') a ⋙ q.ι ⋙ H' = p.ι ⋙ F :=
  congrArg (fun J => p.ι ⋙ F ⋙ J) h

/-- Reading the entire marked diagram after selection agrees with
the full inclusion on the original locus of Theorem 8.6. -/
theorem selectRead :
    letI := independentLawfulGroupoid J T
    letI := G
    letI := H
    selectLocus L J d K ⋙ (B).ι ⋙ readMarked M J = (A).ι ⋙ readMarked L J := by
  letI := independentLawfulGroupoid J T
  letI := G
  letI := H
  exact read_lift A B (readMarked L J) (putMarked M J) (readMarked M J)
    (putRead (T := T) M J) (fun X =>
      (L X.obj.1).select_admits (K X.obj.1) (d X.obj.1) X.obj.2.val X.property)

end SHIGURE.ConstrainedChanges.DiagramLaws
