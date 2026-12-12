import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientEvaluation

/-! # The recorded actions at every coefficient arrow

## Implementation notes

The fully faithful construction changes neither the chosen
re-extraction nor its specified naturality square.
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

variable {X Y : CoefficientBase P} (f : X ⟶ Y)

/-- In Theorem 8.6 the coherent coefficient action at an arbitrary
base arrow uses precisely the given recorded pullback functor. -/
theorem coefficientMatrixFamily_action :
    ((coefficientMatrixFamily J).map f.toLoc).toFunctor = coefficientBaseRecorded J f := rfl

/-- Theorem 8.6 uses the comparison with the actual admitted
locus for every map preserving the specified sections. -/
theorem coefficientEvaluation_naturality :
    (coefficientEvaluation J).naturality f = coefficientBaseRecordedSquare J f := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
