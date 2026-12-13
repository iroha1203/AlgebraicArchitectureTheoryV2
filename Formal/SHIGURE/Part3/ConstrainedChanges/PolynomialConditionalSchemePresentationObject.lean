import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeSolutionEquiv

/-! # Agreement of the scheme and groupoid readouts

## Implementation notes

The evaluation functor is built from the polynomial value by
invariance on the original comparison groupoid. Its formula follows
from the previously proved coordinate round trip.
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
local notation "schemePts" => FiniteConditionalSchemePoint (S := S) P Q same edge side a
  polynomials equations units

variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

local notation "ev" => polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant
local notation "rep" => finiteConditionalSchemeEquivalence (S := S) P Q same T edge side a
  polynomials equations units invariant

/-- The object map in the basis-forgetting groupoid equivalence
of Corollary 8.9 is precisely the basis-preserving bijection. -/
theorem schemePresentation_object :
    letI := G
    ∀ p : schemePts, (rep).functor.obj p =
      schemeSolutionEquiv (S := S) P Q same T edge side a polynomials equations units ev
        (originalValue_formula (S := S) P Q same T edge side a polynomials) p := by
  letI := G
  intro p
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
