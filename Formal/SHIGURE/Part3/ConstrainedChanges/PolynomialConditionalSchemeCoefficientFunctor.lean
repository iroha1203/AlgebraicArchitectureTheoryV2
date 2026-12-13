import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemeEndpointCoefficientIso
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLiftSolutionPoints

/-! # The scheme action on all conditional comparisons

## Implementation notes

Read a point of the actual relative spectrum by precomposition.
Lift its original fixed-endpoint comparison to the groupoid of
the affine components using full faithfulness on all arrows.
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
local notation "schU" => FiniteConditionalSchemeGroupoid (S := U) P Q same T edge side a
  polynomials equations units invariantU
local notation "rep" => finiteConditionalSchemeEquivalence (S := S) P Q same T edge side a
  polynomials equations units invariant
local notation "repU" => finiteConditionalSchemeEquivalence (S := U) P Q same T edge side a
  polynomials equations units invariantU
local notation "pull" => schemePointMap P Q same edge side a polynomials equations units b
local notation "cmp" => schemeEndpointCoefficientIso P Q same T edge side a polynomials equations units b
local notation "change" => endpointCoefficientFunctor P Q same T edge side a b

/-- Corollary 8.9. The precomposition map on the relative spectra
extends to the entire basis-forgetting groupoid. -/
def schemeCoefficientFunctor :
    letI := G
    letI := H
    sch ⥤ schU := by
  letI := G
  letI := H
  exact liftSolutionPoints (solutionRecords repU) (solutionRecordsFullyFaithful repU)
    (solutionRecords rep ⋙ change) pull cmp

/-- The action on all original comparisons commutes with reading
the fixed record, including the identification with the extension of a. -/
def schemeCoefficientSquare :
    letI := G
    letI := H
    schemeCoefficientFunctor P Q same T edge side a polynomials equations units b invariant invariantU ⋙
      solutionRecords repU ≅ solutionRecords rep ⋙ change := by
  letI := G
  letI := H
  exact liftSolutionPointsIso (solutionRecords repU) (solutionRecordsFullyFaithful repU)
    (solutionRecords rep ⋙ change) pull cmp

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
