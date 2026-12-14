import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPullbackFixedPin
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleDiagram

/-! # The original signed polynomial diagram on its two localization maps -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SheafPolynomialTwoThreeDescentExamples
open SemanticChanges SemanticChanges.CompletionCandidates

/-- View each localization over the integers as a base for Theorem 8.6 coefficient change. -/
private abbrev chartBase (i : Fin 2) : Over (Spec (.of ℤ)) := Over.mk (localMap i)

/-- Use the localization morphism over the integral base to pull back the Theorem 8.6 diagram and
fixed marks. -/
private def chartMap (i : Fin 2) : chartBase i ⟶ integral :=
  Over.homMk (localMap i) (Category.comp_id _)

/-- Use the absence of named relations to form the signed diagram's execution for Theorem 8.6 base
change. -/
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
