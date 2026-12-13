import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeCoefficientFunctor

/-! # The prescribed components of the affine comparison

## Implementation notes

The action is defined by lifting all original endpoint arrows.
Read back its object map in the chosen affine components.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
  PolynomialTotalTerminals PolynomialSupportedTerminals FinitePolynomialEndpointAbsolute
  FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAffine

variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
  [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S]
  [Algebra R U] [Algebra k U] [IsScalarTower k R U]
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
  (b : S →ₐ[R] U)

variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

variable (invariantU :
  letI := indexedSemanticGroupoid (R := U) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := U) P Q same T edge side)
      (fixedAtTest (S := U) a)}, (x ⟶ y) →
    originalValue (S := U) P Q same T edge side a polynomials x =
      originalValue (S := U) P Q same T edge side a polynomials y)

local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "H" => indexedSemanticGroupoid (R := U) P Q same T
local notation "sch" => FiniteConditionalSchemeGroupoid (S := S) P Q same T edge side a
  polynomials equations units invariant
local notation "pull" => schemePointMap P Q same edge side a polynomials equations units b

local notation "move" => schemeCoefficientFunctor P Q same T edge side a
  polynomials equations units b invariant invariantU

/-- Corollary 8.9. On objects the lifted action uses geometric
precomposition on the actual components, retaining their indices. -/
theorem schemeCoefficientFunctor_point :
    letI := G
    letI := H
    ∀ p : sch, (move).obj p = pull p := by
  letI := G
  letI := H
  intro p
  rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
