import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeBijection
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeSolutionEquiv

/-! # Relative scheme points over the original diagrams with vertex Laws

## Implementation notes

Compiling the Laws of Definition 6.1 changes the coordinate ring.
Evaluate the polynomials after packing the diagram, keeping the actual
identification of Construction 8.8. -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
  FinitePolynomialConditionalAffine

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "P₀" => (fun i => compile (L i))
local notation "T₀" => index L T
local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "G₀" => indexedSemanticGroupoid (R := S) P₀ Q same T₀
local notation "F₀" => FinitePolynomialConditional.endpoint (R := S) P₀ Q same T₀ edge side

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra R S] [IsScalarTower k R S]
  (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
  {q s t : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (compile (L i))
    (originalVertexFromShape (fun j => compile (L j)) Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) (fun j => compile (L j)) Q same edge side a i τ)
  (equations : Fin s → MvPolynomial (Fin q) R)
  (units : Fin t → MvPolynomial (Fin q) R)

local notation "fixed" => fixedAtTest (S := S) a
local notation "V" => PolynomialEvaluationChart.valueLocus equations units S
local notation "read" => chartEndpointObjectEquiv (S := S) P₀ Q same T₀ edge side a
local notation "value" => chartValue (S := S) P₀ Q same edge side a polynomials
local notation "pts" => FiniteConditionalSchemePoint (S := S) P₀ Q same edge side a
  polynomials equations units
/-- Corollary 8.9 with bases. The polynomial formula on the finite chart
gives a bijection onto all solutions on the original Law-satisfying diagrams. -/
def schemeSolutions :
    letI := G
    letI := G₀
    ∀ (ev : EndpointFiber F₀ fixed ⥤ Discrete (Fin q → S)),
      (∀ x, (ev.obj (read x)).as = value x) →
      pts ≃ EvaluatedFiber ((schemeEndpoint L T edge side fixed).inverse ⋙ ev) V := by
  letI := G
  letI := G₀
  intro ev formula
  exact (schemeSolutionEquiv (S := S) P₀ Q same T₀ edge side a polynomials equations units
    ev formula).trans (evaluatedBijection (schemeEndpoint L T edge side fixed)
      (schemeEndpoint_bijective L T edge side fixed) ev V)

end SHIGURE.ConstrainedChanges.DiagramLaws
