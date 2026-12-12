import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBase
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocus

/-! # The independent admitted locus over the coefficient base

## Implementation notes

The equality attached to a base arrow is used only to prove admission.
The underlying map on diagrams and all their arrows remains the original
independent pullback. This lets the full subcategory inherit its comparisons.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)

/-- At a base with the given translations and prescribed values of Definition 8.5,
the semantic fiber of Theorem 8.6 retains all admitted independent diagrams. -/
def coefficientBaseLocusCat (X : CoefficientBase P) :=
  letI := independentLawfulGroupoid J X.1.unop
  Cat.of (markedAtlasLocus J X.2).FullSubcategory

variable {X Y : CoefficientBase P} (f : X ⟶ Y)

/-- For any coefficient map of Theorem 8.6 the pulled diagram satisfies
the atlas conditions with the target values, since Definition 8.5 prescribes
exactly the sections identified by the base arrow. -/
theorem coefficientBaseAdmits :
    letI := independentLawfulGroupoid J X.1.unop
    letI := independentLawfulGroupoid J Y.1.unop
    ∀ A, markedAtlasLocus J X.2 A →
      markedAtlasLocus J Y.2 ((originalIndependentPullback J f.val.unop).obj A) := by
  letI := independentLawfulGroupoid J X.1.unop
  letI := independentLawfulGroupoid J Y.1.unop
  intro A h
  let admitted := fun d : ∀ i, OriginalExtraCoordinates (P i) Y.1.unop =>
    markedAtlasLocus J d ((originalIndependentPullback J f.val.unop).obj A)
  exact (congrArg admitted f.property).mp (coefficientMarked_admits J f.val.unop X.2 A h)

/-- Restrict the arbitrary pullback of Theorem 8.6 using the prescribed
target values of Definition 8.5. On a canonical base arrow this reduces
to the original coefficientLocus on both objects and comparisons. -/
def coefficientBaseLocus : coefficientBaseLocusCat J X ⥤ coefficientBaseLocusCat J Y := by
  letI := independentLawfulGroupoid J X.1.unop
  letI := independentLawfulGroupoid J Y.1.unop
  exact (markedAtlasLocus J Y.2).lift
    ((markedAtlasLocus J X.2).ι ⋙ originalIndependentPullback J f.val.unop)
    (fun A => coefficientBaseAdmits J f A.obj A.property)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
