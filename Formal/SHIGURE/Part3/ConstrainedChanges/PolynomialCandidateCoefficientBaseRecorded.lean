import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExtendCoefficientAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBaseLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientRecordedSquare

/-! # The recorded evaluation square over the coefficient base

## Implementation notes

Use the equality on a base arrow to identify the target declarations.
This keeps the specified affine refinement and its inverse entries even
when the target is shared by two different coefficient maps.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)

/-- The syntactic fiber of Theorem 8.6 carries the arrays, inverse records
and all matrix arrows for the specified translations of Definition 8.5. -/
def coefficientBaseRecordedCat (X : CoefficientBase P) :=
  letI := recordedMatrixGroupoid J X.2
  Cat.of (Σ i, RecordedCandidate X.2 i)

/-- At each coefficient base the evaluation of Theorem 8.6 is
the equivalence for the prescribed locus of Definition 8.5. -/
def coefficientBaseEvaluation (X : CoefficientBase P) :
    coefficientBaseRecordedCat J X ≌ coefficientBaseLocusCat J X := by
  letI := independentLawfulGroupoid J X.1.unop
  letI := recordedMatrixGroupoid J X.2
  exact recordedMatrixLocusEquivalence J X.2

/-- At the prescribed target of Theorem 8.6 use the matrix
re-extraction functor itself, with its actual chart choices. -/
def recordedAtPulledValues {X Y : (Over (Spec (.of k)))ᵒᵖ}
    (g : X ⟶ Y) (d : (coefficientDeclarations P).obj X) :
    coefficientBaseRecordedCat J ((coefficientDeclarations P).elementsMk X d) ⥤
      coefficientBaseRecordedCat J ((coefficientDeclarations P).elementsMk Y
        ((coefficientDeclarations P).map g d)) :=
  coefficientRecorded J g.unop d

variable {X Y : CoefficientBase P} (f : X ⟶ Y)

/-- Re-extract the records of Definition 8.5 after an arbitrary coefficient
map of Theorem 8.6 and retain its actual matrix action at the target. -/
def coefficientBaseRecorded :
    coefficientBaseRecordedCat J X ⥤ coefficientBaseRecordedCat J Y :=
  extendCoefficientAction (coefficientDeclarations P) (coefficientBaseRecordedCat J)
    (recordedAtPulledValues J) f

/-- The evaluation comparison of Theorem 8.6 for an arbitrary base arrow
is the original natural isomorphism on all recorded matrices of Definition 8.5
after identifying the target prescribed sections. -/
def coefficientBaseRecordedSquare :
    coefficientBaseRecorded J f ⋙ (coefficientBaseEvaluation J Y).functor ≅
      (coefficientBaseEvaluation J X).functor ⋙ coefficientBaseLocus J f := by
  rcases Y with ⟨U, d⟩
  rcases f with ⟨g, h⟩
  change X.1 ⟶ U at g
  change ((coefficientDeclarations P).map g X.2) = d at h
  subst d
  letI := independentLawfulGroupoid J X.1.unop
  letI := independentLawfulGroupoid J U.unop
  letI := recordedMatrixGroupoid J X.2
  letI := recordedMatrixGroupoid J ((coefficientDeclarations P).map g X.2)
  exact coefficientRecordedSquare J g.unop X.2

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
