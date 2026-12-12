import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedCoefficientFiber

/-! # The coefficient action on the generated expressions

## Implementation notes

The action applies the original matrix pullback to the normal
form, then restores by quotation on those very charts. The
coherence is lifted from the existing family of arrays.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same)

local notation "D" => framedSyntaxCat J
local notation "G" => coefficientMatrixFamily J
local notation "E" => framedFiberEquivalence J

/-- Theorem 8.6. Apply coefficient change and normalize on
the chosen refinement for each base arrow. -/
def framedCoefficientAction {a b : CoefficientBase P} (f : a ⟶ b) :
    D a ⥤ D b :=
  quotedChange ((E a).functor ⋙ ((G).map f.toLoc).toFunctor) (framedFiberQuote J b)

/-- Theorem 8.6. The actual evaluation square for the normal
form on any prescribed pullback of the sections. -/
def framedCoefficientSquare {a b : CoefficientBase P} (f : a ⟶ b) :
    framedCoefficientAction J f ⋙ (E b).functor ≅ (E a).functor ⋙ ((G).map f.toLoc).toFunctor :=
  quotedChangeIso ((E a).functor ⋙ ((G).map f.toLoc).toFunctor)
    (framedFiberQuote J b) (E b).functor (framedFiberQuoteIso J b)

/-- Theorem 8.6. The unit and compositor of the actual actions
are recovered from their fully faithful matrix normal forms. -/
def framedCoefficientTransport : FaithfulTransport G D :=
  FaithfulTransport.ofFullyFaithful G D (fun a => (E a).functor)
    (fun a => (E a).fullyFaithfulFunctor)
    (fun f => framedCoefficientAction J f) (fun f => framedCoefficientSquare J f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
