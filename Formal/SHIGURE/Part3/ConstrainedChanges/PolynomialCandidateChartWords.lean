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

/-- Definition 8.5. The underlying array after the individual
vertex rules have checked degrees and Laws, before checking the
whole diagram, fixed identifications and additional equations. -/
def chartData (w : ChartWords P R) : P.RawData R :=
  diagramAssemblyRaw P (chartValues P w)

/-- Definition 8.5. The inverse variables supplied by the words. -/
def chartInverses (w : ChartWords P R) : P.UnitName → R :=
  diagramAssemblyInverse P (chartValues P w)

/-- Theorem 8.6. The full expression is checked before
reading the bounded list of coefficients. No defined ChartWords
can fail this test, since the only rule returning a vertex record
is primitive assembly, whose domain already checks the bound. -/
def ChartBounded (w : ChartWords P R) : Prop :=
  ∀ v, (chartValues P w (.inl v)).HasDegreeBounds (P.degree v)

/-- Theorem 8.6. Every defined vertex word is already bounded
by the degree check of its last rule. -/
theorem chartWords_bounded (w : ChartWords P R) : ChartBounded P w := by
  let good : (t : DiagramRuleType P) → diagramRuleData P R t → Prop
    | some (.inl ⟨v, none⟩), C => C.HasDegreeBounds (P.degree v)
    | _, _ => True
  have closed : ∀ {t : (diagramRuleShape P).TypeName}
      {e : RuleExpr (wholeDiagramRules P R) t} {x : (wholeDiagramRules P R).Data t},
      RuleEvaluates e x → good t x := by
    intro t e x ev
    cases ev with
    | app r p args values eval dom =>
      change DiagramRule P at r
      cases r with
      | scalar => exact True.intro
      | assemble => exact True.intro
      | vertex v rule =>
        cases rule with
        | arithmetic => exact True.intro
        | assemble => exact dom.1
  intro v
  exact closed (w (.inl v)).evaluates

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
