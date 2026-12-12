import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedAssemblyRules
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedMatrixGroupoid
import Formal.SHIGURE.Part3.ConstrainedChanges.RecordComparisonNormalForms

/-! # The comparison presentation of the generated local expressions

## Implementation notes

Use the comparison generators of the actual indexed matrix
groupoid on the assembly output. Its relations are precisely
the identity, composition and inverse word relations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "M" => recordedMatrixGroupoid J decl
local notation "rules" => framedAssemblyRules decl

/-- Definition 8.5. The syntax of local expressions and words
in the full matrix comparisons of the assembled candidates. -/
abbrev FramedSyntax :=
  letI := M
  SyntaxGroupoid (recordComparisonPresentation rules)

/-- Theorem 8.6. The assembled normal form and the matrix
comparison determined by each word. -/
def framedNormalForm :
    letI := M
    FramedSyntax J decl ⥤ (Σ i, RecordedCandidate decl i) :=
  letI := M
  recordComparisonEvaluation rules

/-- Theorem 8.6. Quotation gives an actual syntax object. -/
def framedSyntaxQuote (X : Σ i, RecordedCandidate decl i) : FramedSyntax J decl :=
  letI := M
  (CategoryTheory.Quotient.functor (RecordComparisonRelation rules)).obj
    ((Quiver.FreeGroupoid.of (RuleVertex (RuleComparisonGraph.recordArrows rules))).obj
      ⟨framedAssemblyCandidate decl X⟩)

/-- Theorem 8.6. Generation followed by evaluation returns
the original recorded object, not just its isomorphism class. -/
theorem framedSyntaxQuote_obj (X : Σ i, RecordedCandidate decl i) :
    letI := M
    (framedNormalForm J decl).obj (framedSyntaxQuote J decl X) = X :=
  framedAssemblyCandidate_eval decl X

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
