import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignFamilyLoopMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOnePointObservation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestSolutionDetect

/-! # Testing the generated solution family on integral translations

## Implementation notes

The same signed integral diagram gives solutions at all test
algebras with the full predicate. The empty predicate rejects
them on the same observation, even over the zero ring.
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
/-- Declaration for the family test of Corollary 8.9. Fixing the positive section lets the full and
empty predicates be compared on the same integral input. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "p" => 𝟙 (Spec (CommRingCat.of ℤ))
local notation "A" => declaredAlgebraTests p decl
local notation "base" => CommAlgCat.of ℤ ℤ

variable (side : EndpointChoice)
local notation "endpoint" => FamilyComparison.comp (testChange index A signEdge)
  (EndpointChoice.family (testModels A) side)

local notation "G" => independentLawfulGroupoid index integral
local notation "L" => coefficientBaseLocus index (declaredInitialArrow p decl)

/-- Corollary 8.9. Over every test algebra, the sign example
has a nonidentity syntax comparison for the full predicate
and no syntax solution for the empty predicate. -/
theorem signSolutionFamily_detect (X : CommAlgCat.{0} ℤ) :
    letI := G
    let a := ((endpoint).app base).obj ((L).obj signAdmitted)
    let E := (Functor.const (CommAlgCat.{0} ℤ)).obj PUnit.{1}
    let ev := onePointObservation (locusEndpointFamily index A signEdge side a)
    let T := fun V => (testSolutionFamily index A signEdge side a E V ev).obj ⟨X⟩
    (∃ (x : T ⊤) (t : x ⟶ x), t ≠ 𝟙 x) ∧ ¬ Nonempty (T ⊥) := by
  letI := G
  intro a E ev T
  exact testSolution_detect index A signEdge side ((L).obj signAdmitted) ((L).map signLoop)
    (signFamilyLoop_map side) X (signFamilyLoop_ne X) E ev

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
