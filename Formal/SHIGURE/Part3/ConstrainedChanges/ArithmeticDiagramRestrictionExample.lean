import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingExample
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminalExamples

/-! # A proper restriction with nonempty arithmetic Laws at both vertices

## Implementation notes

Testing two true equations separates syntactic support from truth on
a model. A false discarded equation could never occur on the source
diagram of the restriction.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.ArithmeticContextExample

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals RichProperWholeFixture DeclarationContext RealizationFamilies
  ActualModelExamples ArithmeticSupport

/-- The observation has the same state input as the quantity and a different output. -/
def observation : PolynomialTerm ℤ signature [.state] .value :=
  .total (sig := signature) Total.observe (fun i => .var i.2)

/-- Test a doubled output on each of the two distinct original primitives. -/
def pair : DiagramLaws finiteSpec where
  Name _ := Bool
  finite _ := inferInstance
  law _ b := if b then
    ⟨[.state], .value, .add observation observation, .smul 2 observation⟩
    else ArithmeticMovingExample.laws 2 ()

/-- Keep the quantity equation and forget the observation equation at both vertices. -/
def active := pair.select (fun _ => {false})

/-- The original diagram satisfies both equations on every algebra. -/
theorem holds : pair.Holds diagram := by
  intro v i K _ _ x
  cases i
  · funext j
    change _ + _ = algebraMap ℤ K (algebraMap ℤ ℤ 2) * _
    simp [two_mul]
  · funext j
    change _ + _ = algebraMap ℤ K (algebraMap ℤ ℤ 2) * _
    simp [two_mul]

/-- The retained Law uses the quantity but never the deleted observation. -/
theorem enough (v : finiteSpec.shape.Vertex) (i : active.Name v) :
    names (P := diagramPresentation finiteSpec v) (active.law v i) ⊆
      (properU v).declarations := by
  rcases i with ⟨i,h⟩
  change i = false at h
  subst i
  intro d hd
  change d ≠ .total .observe
  intro e
  subst d
  change Declaration.total Total.observe ∈ names (P := NaturalInterpretationContextExamples.presentation)
    (ArithmeticMovingExample.laws 2 ()) at hd
  simp [ArithmeticMovingExample.laws, ArithmeticMovingExample.square, names, symbols,
    Declaration.sorts] at hd

/-- The very same declaration context rejects the other Law despite
its semantic validity. -/
theorem missing :
    ¬ names (P := diagramPresentation finiteSpec false) (pair.law false true) ⊆
      (properU false).declarations := by
  intro h
  have bad := h (a := .total .observe) (by
    simp [names, pair, observation, symbols])
  exact bad rfl

/-- Original fixed, extra and unit conditions together with the retained Law. -/
def restriction : active.Restriction properU :=
  ⟨pathTrees, proper_closed, fixedSorts, fixedTotals, fixedQuantities, extraSupport, unitSupport, enough⟩

end SHIGURE.ConstrainedChanges.ArithmeticContextExample
