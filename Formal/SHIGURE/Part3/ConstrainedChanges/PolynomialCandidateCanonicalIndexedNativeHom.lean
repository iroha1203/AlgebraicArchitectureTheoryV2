import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalIndexedMarkedFiber

/-! # All original whole marked comparisons at every original index arrow

## Implementation notes

Take the dependent sum of the fixed-index equivalences over the original
index Hom type. The result is a native marked Hom equivalence for the
independently chosen covers of the two chart objects.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k))) (D E : IndexedChartObject (P := P) T)

/-- All original whole comparisons with their simultaneous original pin equations
recover every native marked Hom, retaining its original index arrow. -/
def canonicalIndexedNativeHomEquiv :=
  (Equiv.sigmaCongrRight (fun φ => canonicalIndexedMarkedNativeFiberEquiv J T D E φ)).trans
    (Equiv.sigmaFiberEquiv (fun W : NativeMarkedHom J T D E => W.val.index))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
