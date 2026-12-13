import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLociPoints
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionObjectEquiv

/-! # Complete finite coordinates for any polynomial observation

## Implementation notes

Apply the polynomial formula to the original evaluation, which
is a functor on the fixed-endpoint records. Use the same tuple
of coefficients, identification, inverse and unit variables.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "fixed" => fixedAtTest (S := S) a
local notation "V" => PolynomialEvaluationChart.valueLocus equations units S
local notation "read" => chartEndpointObjectEquiv (S := S) P Q same T edge side a
local notation "value" => chartValue (S := S) P Q same edge side a polynomials
local notation "pts" => FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units
local notation "sol" => FinitePolynomialConditional.Solutions (R := S) P Q same T edge side fixed

/-- Corollary 8.9. Under the chart formula for the original
evaluation the finite tuples are in bijection with all solutions. -/
def finiteTupleSolutionEquiv :
    letI := G
    ∀ (ev : EndpointFiber F fixed ⥤ Discrete (Fin q → S)),
      (∀ x, (ev.obj (read x)).as = value x) → pts ≃ sol ev V := by
  letI := G
  intro ev formula
  let coord := finiteConditionalPointEquiv (S := S) P Q same edge side a polynomials equations units
  let good : {x // value x ∈ V} ≃ {y // (ev.obj y).as ∈ V} :=
    (read).subtypeEquiv (fun x => by rw [formula x])
  exact coord.trans (good.trans (solutionObjectEquiv ev V))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
