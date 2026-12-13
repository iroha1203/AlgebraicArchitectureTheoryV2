import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusChangeRead
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignLoop

/-! # Testing the coherent edge at both ends

## Implementation notes

The underlying record has a nonidentity translation even though
the coherent reading at either end has identity component.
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
/-- Declaration for Construction 8.8. Prescribing one on both charts allows a single translation
comparison to be tested at either end of the edge. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral

/-- Construction 8.8. Forgetting to either endpoint cannot detect
the nonidentity comparison of this admitted integral record. -/
theorem signChangeFamily_loop (side : EndpointChoice) :
    letI := G
    signLoop ≠ 𝟙 signAdmitted ∧
      (readLocusChange index signEdge decl ⋙ side.functor _).map signLoop = 𝟙 _ := by
  letI := G
  rw [locusChangeFamily_app]
  exact ⟨signLoop_ne, signLoop_map side⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
