import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSyntaxBaseAction

/-! # Reading the original normal form and quotation in a fiber

## Implementation notes

Keep the types of the two functors in the original groupoids.
This avoids expanding the coherence of the coefficient family.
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

open Opposite

variable {T : Over (Spec (.of k))} (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "a" => Functor.elementsMk (coefficientDeclarations P) (op T) decl
local notation "M" => recordedMatrixGroupoid J decl

/-- Theorem 8.6. Each source component is exactly the normal form. -/
theorem framedFiber_normal :
    letI := M
    (framedFiberEquivalence J a).functor = framedNormalForm J decl := by
  letI := M
  exact (rfl : (framedNormalEquivalence J decl).functor = framedNormalForm J decl)

/-- Theorem 8.6. Target quotation uses the specified local words. -/
theorem framedFiber_restore :
    letI := M
    framedFiberQuote J a = framedRestoration J decl := by
  letI := M
  exact (rfl : framedRestoration J decl = framedRestoration J decl)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
