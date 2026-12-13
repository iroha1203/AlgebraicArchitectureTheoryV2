import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTotalComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalJointTransport

/-! # Coefficient and supported context transport of all original polynomial changes -/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.TotalComparisons

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
open SHIGURE.ConstrainedChanges.NativeDecoratedTransport

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Use closed contexts of theories without relations or partial operations to transport polynomial
changes over schemes in Theorem 7.6. -/
private abbrev nativeChanges (U : D.ClosedContextFamily) :=
  changeFamily (totalCoefficientFamily (SheafContextFamilies.chosenCoefficientFamily D U))

/-- Retain the mixed comparisons of Theorem 7.6 over each scheme for the chosen closed context of
polynomial theories. -/
private abbrev originalFibers (U : D.ClosedContextFamily) (X : Scheme.{u}ᵒᵖ) :=
  Cat.of (MixedGroupoid (ContextFamilies.chosenTheory D U) X.unop)

/-- Apply the mixed equivalence of Theorem 7.6 in each closed context to transfer coefficient
transport to the original polynomial comparisons. -/
private def originalEquivalence (U : D.ClosedContextFamily) (X : Scheme.{u}ᵒᵖ) :
    originalFibers D U X ≌ (nativeChanges D U).obj ⟨X⟩ :=
  mixedEquivalence (ContextFamilies.chosenTheory D U) X.unop

/-- The coefficients act on independent polynomial change data with the
original whole transport, unit and compositor. -/
def originalCoefficientFamily (U : D.ClosedContextFamily) :=
  equivalentFiberFamily (nativeChanges D U) (originalFibers D U) (originalEquivalence D U)

/-- Evaluation on all original changes and comparisons commutes coherently
with arbitrary coefficient change. -/
def originalCoefficientEvaluation (U : D.ClosedContextFamily) :
    FamilyComparison (originalCoefficientFamily D U) (nativeChanges D U) :=
  equivalentFiberEvaluation (nativeChanges D U) (originalFibers D U) (originalEquivalence D U)

/-- Restriction uses the original polynomial context functor and its original
coefficient/context cell, with complete primitive readback at the target. -/
def originalContextComparison {U V : D.ClosedContextFamily} (inside : U ≤ V) :
    FamilyComparison (originalCoefficientFamily D V) (originalCoefficientFamily D U) :=
  ((originalCoefficientEvaluation D V).comp (polynomialWholeChanges D inside)).comp
    (equivalentFiberRestoration (nativeChanges D U) (originalFibers D U) (originalEquivalence D U))

end SHIGURE.PolynomialRealizations.TotalComparisons
