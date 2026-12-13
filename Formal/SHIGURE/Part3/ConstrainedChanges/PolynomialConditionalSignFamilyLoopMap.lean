import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestEndpointLoopMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignFamilyLoop

/-! # Invisibility of the translation at the fixed end

## Implementation notes

Use the same change comparison over the initial arrow of the
coefficient family. The calculation works for both endpoint choices.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- Use the translation group from the integral comparison in Corollary 8.9. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The same theory and names remain at the two ends of the loop. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for the endpoint calculation of Construction 8.8. Prescribing one on both charts
permits projection of the transported loop at either end. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral

local notation "p" => 𝟙 (Spec (CommRingCat.of ℤ))
local notation "A" => declaredAlgebraTests p decl
local notation "base" => CommAlgCat.of ℤ ℤ
local notation "f₀" => declaredInitialArrow p decl

variable (side : EndpointChoice)
local notation "endpoint" => FamilyComparison.comp (testChange index A signEdge)
  (EndpointChoice.family (testModels A) side)

/-- In Construction 8.8 the swap is invisible at either end
after passage to the initial test algebra. -/
theorem signFamilyLoop_map :
    letI := G
    ((endpoint).app base).map ((coefficientBaseLocus index f₀).map signLoop) = 𝟙 _ := by
  letI := G
  have hs := (signChangeFamily_loop side).2
  have h := testEndpointLoop_map index A signEdge side decl base f₀ (x := signAdmitted)
    signLoop hs
  exact h

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
