import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemePresentationObject
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionMatrixEquiv

/-! # All matrix comparisons between affine scheme points

## Implementation notes

Forget the bases without taking isomorphism classes. In
particular a translation invisible on the selected endpoint
can still occur as part of a nonidentity comparison.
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
local notation "V" => PolynomialEvaluationChart.valueLocus equations units S

variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

local notation "ev" => polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant
local notation "rep" => finiteConditionalSchemeEquivalence (S := S) P Q same T edge side a
  polynomials equations units invariant
local notation "sch" => FiniteConditionalSchemeGroupoid (S := S) P Q same T edge side a
  polynomials equations units invariant

open PolynomialIndexedMatrixComparisons

local notation "F" => FinitePolynomialConditional.endpoint (R := S) P Q same T edge side
local notation "decode" => CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor rep)

/-- Corollary 8.9. Scheme-point comparisons correspond to all
invertible matrix families satisfying the original triangle. -/
def schemeMatrixEquiv :
    letI := G
    ∀ (p r : sch), (p ⟶ r) ≃
      {M : OriginalMatrixComparison (S := S) P Q same T (decode p).fst.fst (decode r).fst.fst //
        (F).map M.toNative ≫ (decode r).fst.iso.hom = (decode p).fst.iso.hom} := by
  letI := G
  intro p r
  exact ((rep).fullyFaithfulFunctor.homEquiv (X := p) (Y := r)).trans
    (solutionMatrixEquiv (S := S) P Q same T edge side a ev V (decode p) (decode r))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
