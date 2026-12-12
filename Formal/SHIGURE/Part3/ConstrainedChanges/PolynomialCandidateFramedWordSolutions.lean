import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNormalForm
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRecordedResidualHom

/-! # Every generated comparison is a primitive coefficient solution

## Implementation notes

Reduce actual words first, keeping both generated endpoints.
The full solution set retains the original translation even
when it acts trivially on all vertex coordinates.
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

/-- Theorem 8.6. The word quotient has exactly the coefficient
solutions on the common refinement of the two normal forms. -/
def framedWordSolutions (x y : FramedSyntax J decl) :
    letI := M
    (x ⟶ y) ≃ RecordedResidualHom J decl
      ((framedNormalForm J decl).obj x) ((framedNormalForm J decl).obj y) :=
  letI := M
  let H : (framedNormalForm J decl).FullyFaithful :=
    recordComparisonEvaluationFullyFaithful rules
  H.homEquiv.trans (recordedResidualEquiv J decl
      ((framedNormalForm J decl).obj x) ((framedNormalForm J decl).obj y)).symm

/-- Theorem 8.6. The full matrix label of the reduced word is the
one read from its residual solution. -/
theorem framedWordSolutions_recovers {x y : FramedSyntax J decl} (f : x ⟶ y) :
    letI := M
    recordedResidualEquiv J decl ((framedNormalForm J decl).obj x)
      ((framedNormalForm J decl).obj y) (framedWordSolutions J decl x y f) =
        (framedNormalForm J decl).map f :=
  letI := M
  (recordedResidualEquiv J decl ((framedNormalForm J decl).obj x)
    ((framedNormalForm J decl).obj y)).apply_symm_apply ((framedNormalForm J decl).map f)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
