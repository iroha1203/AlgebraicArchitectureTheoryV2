import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAssemblyExact

/-! # The partial assembly on finite chart words

## Implementation notes

The entries determine the record uniquely, so extracting
the record from the domain proof introduces no new choices.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram PolynomialCandidatePointPairwise
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}
    (decl : OriginalExtraCoordinates P T)

/-- Definition 8.5. Compute all positions, then apply the
coefficient, fixed, unit and overlap tests. -/
abbrev CheckedWords :=
  {w : BoundedWords P T // AssemblyChecks decl (wordEntries w)}

/-- Theorem 8.6. The assembled object depends only on the
explicit finite expressions in the given transition data. -/
def assembleWords (w : CheckedWords decl) : Σ C : MarkedAffineCandidate P T, C.Records decl :=
  Classical.choose (AssemblyChecks.realize decl (wordEntries w.val) w.property)

/-- Theorem 8.6. Every supplied entry survives assembly. -/
theorem assembleWords_entries (w : CheckedWords decl) :
    recordedEntries decl (assembleWords decl w) = wordEntries w.val :=
  Classical.choose_spec (AssemblyChecks.realize decl (wordEntries w.val) w.property)

/-- Theorem 8.6. Equality of all entries is exactly equality of
the assembled arrays on their transitions. -/
theorem assembleWords_eq_iff (u v : CheckedWords decl) :
    assembleWords decl u = assembleWords decl v ↔ wordEntries u.val = wordEntries v.val := by
  rw [← assembleWords_entries decl u, ← assembleWords_entries decl v]
  exact (recordedEntries_injective decl).eq_iff.symm

variable (X : Σ C : MarkedAffineCandidate P T, C.Records decl)

/-- Theorem 8.6. Quotation produces a successful computation. -/
def checkedQuote : CheckedWords decl :=
  ⟨framedQuote decl X, by rw [framedQuote_entries]; exact recordedEntries_checks decl X⟩

/-- Theorem 8.6. The original candidate, with every named
identification and every inverse, is the actual output. -/
theorem assembleWords_quote : assembleWords decl (checkedQuote decl X) = X :=
  recordedEntries_injective decl
    ((assembleWords_entries decl (checkedQuote decl X)).trans (framedQuote_entries decl X))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
