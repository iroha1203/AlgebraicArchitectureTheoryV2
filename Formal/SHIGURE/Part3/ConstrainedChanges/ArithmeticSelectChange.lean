import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticFramesSelect
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSheafLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocus

/-! # Selection commutes with arbitrary change of coefficients

## Implementation notes

On the independent locus all the underlying marked objects and maps
are unchanged. Both orders therefore use the identical pullback.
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

variable {U : Over (Spec (.of k))} (f : U ⟶ T)
local notation "pd" => fun i => OriginalExtraCoordinates.pullback f (d i)
local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "M" => fun i => select (L i) (K i)

/-- Theorem 8.6. Change coefficients on the original marked locus,
using the atlas test before and after pullback. -/
def changeSheaf :
    letI := G
    letI := H
    (sheafLocus L J d).FullSubcategory ⥤ (sheafLocus L J pd).FullSubcategory := by
  letI := G
  letI := H
  refine (sheafLocus L J pd).lift ((sheafLocus L J d).ι ⋙ originalIndependentPullback J f) ?_
  rintro ⟨⟨i, A, law⟩, h⟩
  apply ((L i).admits_iff (A.pullback f) ((d i).pullback f)).mp
  exact ((L i).mark A).admitsMarkedAtlas_pullback f _ (((L i).admits_iff A (d i)).mpr h)

/-- The full inclusion forgets only the omitted named equations. -/
def selectSheaf :
    letI := G
    (sheafLocus L J d).FullSubcategory ⥤ (sheafLocus M J d).FullSubcategory := by
  letI := G
  exact (sheafLocus M J d).lift (sheafLocus L J d).ι
    (fun X => ⟨X.property.1, (L X.obj.1).sheafHolds_select (K X.obj.1) _ X.property.2⟩)

/-- Selection and change of coefficients agree on all original objects
and all their comparison arrows, without any flatness condition. -/
theorem selectSheaf_change :
    letI := G
    letI := H
    selectSheaf L J d K ⋙ changeSheaf M J d f =
      changeSheaf L J d f ⋙ selectSheaf L J pd K := by
  letI := G
  letI := H
  rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
