import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedEntriesUnique

/-! # Words on each local member of a framed cover

## Implementation notes

A cover can be infinite. Require finite expressions on each
member separately. Assembly first checks the input degrees
and then reads the entire tuple of coefficients.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open SchemeDescent AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))}

/-- Theorem 8.6. The only parameters beyond the local words
are the cover, frames and C2 transition data. -/
abbrev FramedWords (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k))) :=
  Σ d : FramedTransitions P T, ∀ r : d.U.I₀,
    letI : Algebra k (d.U.X r) := (extraTestScalarMap (T := T) (d.U.f r)).toAlgebra
    LocalWords P (d.U.X r)

/-- Definition 8.5. Read expressions chart by chart, checking
the full bounds before the bounded coefficient readout. -/
abbrev BoundedWords (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k))) :=
  {w : FramedWords P T // ∀ r,
    letI : Algebra k (w.1.U.X r) := (extraTestScalarMap (T := T) (w.1.U.f r)).toAlgebra
    ChartBounded P (w.2 r).1}

/-- Definition 8.5. At this stage the computed entries may
still violate any of the mixed or extra equations. -/
def wordEntries (w : BoundedWords P T) : FramedEntries P T :=
  ⟨w.val.1, fun r =>
    letI : Algebra k (w.val.1.U.X r) := (extraTestScalarMap (T := T) (w.val.1.U.f r)).toAlgebra
    let l := w.val.2 r
    ⟨chartData P l.1, chartInverses P l.1, fixedValues P l.2⟩⟩

variable (decl : OriginalExtraCoordinates P T)
    (X : Σ C : MarkedAffineCandidate P T, C.Records decl)

/-- Theorem 8.6. Generate the original data using local arithmetic
trees and both arrays for each fixed name. -/
def framedQuote : BoundedWords P T :=
  ⟨⟨transitions X.1, fun r => localQuote X.1 decl r (X.2 r)⟩,
    fun r => (localQuote_reads X.1 decl r (X.2 r)).1⟩

/-- Theorem 8.6. This quote returns the original entries at once. -/
theorem framedQuote_entries :
    wordEntries (framedQuote decl X) = recordedEntries decl X := by
  apply congrArg (Sigma.mk (transitions X.1))
  funext r
  have h := localQuote_reads X.1 decl r (X.2 r)
  exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (funext h.2.2.2))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
