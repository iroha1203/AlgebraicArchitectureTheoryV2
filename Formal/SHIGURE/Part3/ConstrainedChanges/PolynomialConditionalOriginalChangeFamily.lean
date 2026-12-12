import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalExecutionChangeFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalReindexChanges
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalBaseChange
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalMarkedFamily

/-! # The change carried by an original marked record

## Implementation notes

First use the faithful reading on all diagrams. Reindex the
comparison that reads one arrow, then identify the change family
with the change family of the reindexed total model category.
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

open Opposite NativeDecoratedTransport

local notation "total" => totalCoefficientFamily LocallyFreePolynomialModels.schemeCoefficientFamily
local notation "overBase" => Functor.op (Over.forget (Spec (CommRingCat.of k)))

/-- Construction 8.8. The category of actual semantic models
over schemes with a specified ground map. -/
def groundModelFamily (k : Type u) [CommRing k] :=
  (Over.forget (Spec (CommRingCat.of k))).op.toPseudoFunctor.comp total

/-- Corollary 8.9. Forget the marked record only when taking
its selected change, with the full coefficient comparison. -/
def originalChangeFamily (edge : S.Edge) :
    FamilyComparison (originalMarkedFamily J) (changeFamily (groundModelFamily k)) :=
  let r := (Quotient.functor S.NamedRelation).map edge.2.2.toPath
  let e := executionChangeFamily total I r
  (originalReadingComparison J).comp
    ((FamilyComparison.baseReindex overBase e).comp (reindexChanges total overBase))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
