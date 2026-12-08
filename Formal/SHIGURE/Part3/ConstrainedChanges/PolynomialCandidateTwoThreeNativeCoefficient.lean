import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPullbackFixedPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleDiagram

/-! # The original signed polynomial diagram on its two localization maps -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SheafPolynomialTwoThreeDescentExamples
open SemanticChanges SemanticChanges.CompletionCandidates

private abbrev chartBase (i : Fin 2) : Over (Spec (.of ℤ)) := Over.mk (localMap i)

private def chartMap (i : Fin 2) : chartBase i ⟶ integral :=
  Over.homMk (localMap i) (Category.comp_id _)

private theorem originalLawful : diagram.OriginalRelations := fun r => nomatch r

/-- The whole original execution follows the actual signed diagram to each localization. -/
def twoThreeOriginalExecution_coefficient (i : Fin 2) :=
  diagram.pullbackOriginalExecutionIso (chartMap i) originalLawful

/-- Every original fixed name on each actual chart reads the pulled original fixed column. -/
theorem twoThreeOriginalFixedPin_coefficient (i : Fin 2) (b : spec.FixedBlock)
    (s : (spec.fixedSignature b).SortType) :
    type_of% (diagram.pullbackFixedPin (chartMap i) b s) :=
  diagram.pullbackFixedPin (chartMap i) b s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
