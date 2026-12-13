import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemePresentationObject

/-! # The affine presentation and the original candidate evaluation

## Implementation notes

Use the independent solutions of (8.1) as the common target.
This compares the chart with the actual finite-free evaluation
of Theorem 8.6, with all of its original comparison arrows.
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
local notation "fixed" => fixedAtTest (S := S) a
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

local notation "CG" => indexedCandidateGroupoid (R := S) P Q same T
local notation "cand" => FinitePolynomialConditional.candidateConditionalEquivalence (R := S)
  P Q same T edge side fixed ev V

/-- Compare two presentations of the same solution groupoid
using the counit on the second presentation. -/
private def compareToSolutions {D C B : Type*} [Category* D] [Category* C] [Category* B]
    (e : D ≌ B) (f : C ≌ B) :
    (e.trans f.symm).functor ⋙ f.functor ≅ e.functor :=
  (Functor.associator e.functor f.inverse f.functor) ≪≫
    Functor.isoWhiskerLeft e.functor f.counitIso ≪≫ e.functor.rightUnitor

/-- Corollary 8.9. A single equivalence between the relative
scheme presentation and the actual syntax candidates. -/
def schemeCandidateEquivalence :=
  letI := G
  letI := CG
  (rep).trans (cand).symm

/-- The comparison to (8.1) is natural on every scheme arrow.
The counit is the one of the actual candidate recovery. -/
def schemeCandidateSquare :
    letI := G
    letI := CG
    (schemeCandidateEquivalence (S := S) P Q same T edge side a
      polynomials equations units invariant).functor ⋙ (cand).functor ≅ (rep).functor := by
  letI := G
  letI := CG
  exact compareToSolutions rep cand

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
