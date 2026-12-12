import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBaseRecorded
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocusFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFullTransport

/-! # Pseudonatural evaluation on all coefficient changes

## Implementation notes

The arrow of the coefficient base retains the equality of the
prescribed values. Use exactly the recorded functors at those
values. Evaluation is fully faithful by the matrix recovery theorem.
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

/-- The chart and matrix actions of Theorem 8.6 lift the actual
coefficient unit and compositor from the independent admitted locus.
All inputs are supplied by the recorded equivalences and squares. -/
def coefficientRecordedTransport :
    FaithfulTransport (coefficientLocusFamily J) (coefficientBaseRecordedCat J) :=
  FaithfulTransport.ofFullyFaithful (coefficientLocusFamily J) (coefficientBaseRecordedCat J)
    (fun a => (coefficientBaseEvaluation J a).functor)
    (fun a => (coefficientBaseEvaluation J a).fullyFaithfulFunctor)
    (fun f => coefficientBaseRecorded J f) (fun f => coefficientBaseRecordedSquare J f)

/-- The coefficient pseudofunctor of the recorded matrix groupoids
of Definition 8.5, with the given pullback and re-extraction. -/
def coefficientMatrixFamily := (coefficientRecordedTransport J).family

/-- The evaluation of Theorem 8.6 is pseudonatural for arbitrary
coefficient changes over the prescribed sections of Definition 8.5. -/
def coefficientEvaluation :
    FamilyComparison (coefficientMatrixFamily J) (coefficientLocusFamily J) :=
  (coefficientRecordedTransport J).comparison

/-- The comparison of Theorem 8.6 at each coefficient object is the
original equivalence of recorded matrices and admitted diagrams. -/
theorem coefficientEvaluation_isEquivalence (a : CoefficientBase P) :
    ((coefficientEvaluation J).app a).IsEquivalence :=
  inferInstanceAs (coefficientBaseEvaluation J a).functor.IsEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
