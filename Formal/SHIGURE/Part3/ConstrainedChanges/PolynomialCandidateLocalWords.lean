import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartQuoteData
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedWords
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedCandidateEvaluation

/-! # The inputs for an entire local marked chart

## Implementation notes

Keep the chosen carriers and their transitions fixed. The
grammar produces all the chart entries, including both halves
of each named identification.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

open IndependentMarkedDiagram

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (C : MarkedAffineCandidate P T)
    (decl : OriginalExtraCoordinates P T) (r : C.U.I₀)

/-- Definition 8.5. Specify the words for the vertex data and
the named GLs independently before checking the chart domain. -/
abbrev LocalWords (P : PolynomialDiagramSpec k) (R : Type u) [CommRing R] [Algebra k R] :=
  ChartWords P R × FixedWords P R

/-- Definition 8.5. Check the full bounds and compare all
local entries of the actual marked candidate. -/
def ReadsChart (t : C.D.prescribedRecord decl r) :
    letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
    LocalWords P (C.U.X r) → Prop :=
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  fun w => ChartBounded P w.1 ∧ chartData P w.1 = (C.D.core r).data ∧
    chartInverses P w.1 = t.val.inverse ∧
    ∀ f, fixedValues P w.2 f = (C.arrays r f).matrices

/-- Theorem 8.6. Quote all scalar and polynomial positions. -/
def localQuote (t : C.D.prescribedRecord decl r) :
    letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
    LocalWords P (C.U.X r) :=
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  ⟨chartQuote P (C.D.core r) t.val.inverse, fixedQuote P C.D r (C.arrays r)⟩

/-- Theorem 8.6. The independent generation tests are satisfied
by this explicit choice, for each member of an arbitrary cover. -/
theorem localQuote_reads (t : C.D.prescribedRecord decl r) :
    ReadsChart C decl r t (localQuote C decl r t) := by
  letI : Algebra k (C.U.X r) := (extraTestScalarMap (T := T) (C.U.f r)).toAlgebra
  exact ⟨chartQuote_bounded P (C.D.core r) t.val.inverse,
    chartQuote_data P (C.D.core r) t.val.inverse, chartQuote_inverse P (C.D.core r) t.val.inverse,
    fixedQuote_values P C.D r (C.arrays r)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
