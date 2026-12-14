import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineMarkedCoefficient
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeSolutionValue

/-! # A constant observation on the marked quadratic chart

## Implementation notes

Keep the same independent marked endpoint and the same equation.
The unit test will vary on this single observation.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open FullOriginalExamples FullOriginalExamples.MarkedEndpoint

open CategoryTheory CategoryTheory.Limits MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates GeneralQuadraticExamples PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples
  ActualModelExamples FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAbsolute
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation

/-- The original quadratic family indexed by its singleton translation. -/
private abbrev family := fun _ : Discrete PUnit.{1} => quadraticSpec
/-- Shape for Construction 8.8. The singleton quadratic family keeps the marked endpoint fixed while
the constant observation is tested for admissibility. -/
private abbrev shape := quadraticSpec.shape
/-- Each translation has the same original diagram shape. -/
private abbrev same := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = shape)
/-- The original singleton diagram index and its shared data. -/
private abbrev index := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})

local notation "G" => indexedSemanticGroupoid (R := ℤ) family shape same index
local notation "F" => FinitePolynomialConditional.endpoint (R := ℤ) family shape same index homEdge
  EndpointChoice.source
local notation "B" => fixedAtTest (S := ℤ) fixed
local notation "read" => chartEndpointObjectEquiv (S := ℤ) family shape same index homEdge
  EndpointChoice.source fixed

/-- The constant polynomial at every original theory component
of the quadratic chart in Corollary 8.9. -/
def quadraticOne (i : Discrete PUnit.{1})
    (τ : diagramPolynomialTheory (family i)
      (originalVertexFromShape family shape same i (selectedVertex shape homEdge .source)) ≅ fixed.of.base) :
    Fin 1 → ComponentPolynomial family shape same homEdge .source fixed i τ :=
  fun _ => 1

/-- The chart formula on the whole independent endpoint groupoid,
including all external theory identifications. -/
theorem quadraticOne_formula :
    letI := G
    let ev : EndpointFiber F B ⥤ Discrete (Fin 1 → ℤ) :=
      (Functor.const _).obj (Discrete.mk (fun _ => 1))
    ∀ x, (ev.obj (read x)).as =
      chartValue (S := ℤ) family shape same homEdge .source fixed quadraticOne x := by
  letI := G
  intro ev x
  rcases x with ⟨i, τ, f, z⟩
  letI : Algebra (BaseRing (R := ℤ) (family i)) ℤ := f.toRingHom.toAlgebra
  funext j
  change (1 : ℤ) = MvPolynomial.aeval z.val (1 : ComponentPolynomial family shape same homEdge .source fixed i τ)
  exact (map_one _).symm

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
