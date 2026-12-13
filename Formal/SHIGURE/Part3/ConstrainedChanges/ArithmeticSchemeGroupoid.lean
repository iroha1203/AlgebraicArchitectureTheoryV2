import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeSolutions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemePresentationObject

/-! # The scheme groupoid over original diagrams with vertex Laws

## Implementation notes

The two presentations in Corollary 8.9 use the same point readout.
Comparing the discrete witness through the object bijection suffices
because each such witness is uniquely determined by its record. -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine
  FinitePolynomialConditionalAffine PolynomialIndexedMatrixComparisons

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S]
  {I : Type u} [Groupoid.{u} I] {P : I → PolynomialDiagramSpec k}
  (L : ∀ i, DiagramLaws (P i))
  {Q : FiniteDiagramPresentation.{u}} {same : ∀ i, (P i).shape = Q}
  (T : OriginalDiagramIndex P Q same) (edge : Q.Edge) (side : EndpointChoice)

local notation "P₀" => (fun i => compile (L i))
local notation "T₀" => index L T
local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "G₀" => indexedSemanticGroupoid (R := S) P₀ Q same T₀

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

variable (invariant :
  letI := indexedSemanticGroupoid (R := S) (fun j => compile (L j)) Q same (index L T)
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S)
      (fun j => compile (L j)) Q same (index L T) edge side) (fixedAtTest (S := S) a)},
      (x ⟶ y) →
    originalValue (S := S) (fun j => compile (L j)) Q same (index L T) edge side a polynomials x =
      originalValue (S := S) (fun j => compile (L j)) Q same (index L T) edge side a polynomials y)

local notation "ev" => polynomialOriginalEvaluation (S := S) P₀ Q same T₀ edge side a
  polynomials invariant
local notation "rep" => finiteConditionalSchemeEquivalence (S := S) P₀ Q same T₀ edge side a
  polynomials equations units invariant
local notation "sch" => FiniteConditionalSchemeGroupoid (S := S) P₀ Q same T₀ edge side a
  polynomials equations units invariant

/-- Corollary 8.9 after forgetting bases, assuming the comparison
invariance of Construction 8.8 for the given polynomial evaluation. -/
def schemeGroupoid :
    letI := G
    letI := G₀
    sch ≌ EvaluatedFiber ((schemeEndpoint L T edge side fixed).inverse ⋙ ev) V := by
  letI := G
  letI := G₀
  exact (rep).trans (evaluatedPresentation
    (schemeEndpoint L T edge side fixed).symm ev V).symm

/-- The basis-forgetting functor of Corollary 8.9 reads exactly the
solution of the point bijection, including the discrete value witness. -/
def schemeGroupoid_object :=
  letI := G
  letI := G₀
  fun (p : sch) =>
    evaluatedGroupoid_point (schemeEndpoint L T edge side fixed)
      (schemeEndpoint_bijective L T edge side fixed) ev V rep
      (schemeSolutionEquiv (S := S) P₀ Q same T₀ edge side a polynomials equations units ev
        (originalValue_formula (S := S) P₀ Q same T₀ edge side a polynomials)) p
      (schemePresentation_object (S := S) P₀ Q same T₀ edge side a polynomials equations units invariant p)

end SHIGURE.ConstrainedChanges.DiagramLaws
