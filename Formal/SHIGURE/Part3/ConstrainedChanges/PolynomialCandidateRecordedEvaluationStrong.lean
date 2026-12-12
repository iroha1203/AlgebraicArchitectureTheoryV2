import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientMatrixAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientCanonicalMap

/-! # Pseudonatural equivalence for the given recorded pullbacks

## Implementation notes

The components are the actual recorded matrix equivalences. The
naturality cells compare with the given evaluation counits on all
base arrows, including nonflat changes.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

open Opposite NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)

/-- For Theorem 8.6 the matrix-to-diagram evaluation is a strong
transformation, with each component an equivalence. -/
def recordedEvaluationStrong :
    Pseudofunctor.StrongTrans (coefficientMatrixFamily J) (coefficientLocusFamily J) :=
  (coefficientEvaluation J).toStrong

/-- At every coefficient object, evaluation in Theorem 8.6 is
the original equivalence for the independent locus of Definition 8.5. -/
theorem recordedEvaluationStrong_equivalence (a : CoefficientBase P) :
    ((recordedEvaluationStrong J).app ⟨a⟩).toFunctor.IsEquivalence :=
  coefficientEvaluation_isEquivalence J a

/-- At each scheme map in Theorem 8.6 the syntax action in the
coherent family uses the original prescribed chart refinements. -/
theorem coefficientMatrixFamily_map (f : U ⟶ T)
    (decl : ∀ i, IndependentMarkedDiagram.OriginalExtraCoordinates (P i) T) :
    letI := recordedMatrixGroupoid J decl
    letI := recordedMatrixGroupoid J (fun i => IndependentMarkedDiagram.OriginalExtraCoordinates.pullback f (decl i))
    ((coefficientMatrixFamily J).map (coefficientBaseArrow f decl).toLoc).toFunctor =
      coefficientRecorded J f decl :=
  (coefficientMatrixFamily_action J (coefficientBaseArrow f decl)).trans (coefficientBaseRecorded_map J f decl)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
