import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAffineCandidate

/-! # Evaluation on the original marked objects

## Implementation notes

Theorem 8.6 starts with an actual chart family. Evaluate the
same arrays and retain the inverse records on their original rings.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {T : Over (Spec (.of k))}

namespace MarkedAffineCandidate

variable (C : MarkedAffineCandidate P T)

/-- Evaluate the arrays of Theorem 8.6 using the four overlap conditions,
which suffice to recover all original relations of Definition 8.5. -/
def evaluate : {A : IndependentMarkedDiagram P T // A.OriginalRelations} :=
  ⟨C.D.evaluateMarked (T := T) (U := C.U) C.overlap C.arrays C.fixed C.common C.sections,
    C.D.evaluateMarked_relations (T := T) (U := C.U) C.overlap C.arrays C.fixed C.common C.sections⟩

/-- The extra locus of Definition 8.5 carries the actual inverse entries
on each chosen chart, as required by Theorem 8.6. -/
abbrev Records (decl : OriginalExtraCoordinates P T) :=
  ∀ r, C.D.prescribedRecord decl r

end MarkedAffineCandidate
end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
