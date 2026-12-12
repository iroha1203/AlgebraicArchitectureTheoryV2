import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramQuotes
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartCore

/-! # Actual arithmetic expressions for the marked chart entries

## Implementation notes

Use the input types of the finite diagram grammar, up to but
excluding its final strict assembly. Marked charts have a
separate GL identification for each fixed name.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : PolynomialDiagramSpec k)

/-- Definition 8.5. Each original vertex, generator entry,
retained parameter entry and unit inverse gets its own typed
finite expression. Only individual expressions have been checked. -/
abbrev ChartWords (R : Type u) [CommRing R] [Algebra k R] :=
  ∀ s : DiagramAssemblySlot P, RuleCandidate (wholeDiagramRules P R) (diagramAssemblyType P s)

/-- Definition 8.5. Evaluate all words in their given types. -/
def chartValues (w : ChartWords P R) :
    ∀ s : DiagramAssemblySlot P, diagramRuleData P R (diagramAssemblyType P s) :=
  fun s => (w s).eval

/-- Definition 8.5. The underlying array, before Law, fixed
identification, and additional equations have been checked. -/
def chartData (w : ChartWords P R) : P.RawData R :=
  diagramAssemblyRaw P (chartValues P w)

/-- Definition 8.5. The inverse variables supplied by the words. -/
def chartInverses (w : ChartWords P R) : P.UnitName → R :=
  diagramAssemblyInverse P (chartValues P w)

/-- Theorem 8.6. The bound is checked on the full expressions,
before reading only the bounded list of coefficients. -/
def ChartBounded (w : ChartWords P R) : Prop :=
  ∀ v, (chartValues P w (.inl v)).HasDegreeBounds (P.degree v)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
