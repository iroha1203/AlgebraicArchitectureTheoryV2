import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSchemePointMap
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineEndpointCoefficientNaturality

/-! # The original endpoint under change of affine test

## Implementation notes

Apply the recovered coefficient and both matrices to the actual
fixed-endpoint comparison. The original observations follow by
evaluation of the same polynomials on those matrices.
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

local notation "G" => indexedSemanticGroupoid (R := S) P Q same T
local notation "H" => indexedSemanticGroupoid (R := U) P Q same T
local notation "schemePts" => FiniteConditionalSchemePoint (S := S) P Q same edge side a
  polynomials equations units
local notation "coords" => schemeCoordinate (S := S) P Q same edge side a polynomials equations units
local notation "coordsU" => schemeCoordinate (S := U) P Q same edge side a polynomials equations units
local notation "pull" => schemePointMap P Q same edge side a polynomials equations units b
local notation "read" => chartEndpointObjectEquiv (S := S) P Q same T edge side a
local notation "readU" => chartEndpointObjectEquiv (S := U) P Q same T edge side a

/-- Corollary 8.9. Precomposition on the affine scheme acts on
the original fixed record with its actual endpoint isomorphism. -/
def schemeEndpointCoefficientIso (p : schemePts) :
    letI := G
    letI := H
    readU (coordsU (pull p)) ≅
      (endpointCoefficientFunctor P Q same T edge side a b).obj (read (coords p)) := by
  letI := G
  letI := H
  rw [schemeCoordinate_map]
  exact chartEndpointCoefficientObjectIso P Q same T edge side a b (coords p)

omit [Algebra k S] [Algebra k U] [IsScalarTower k R S] [IsScalarTower k R U] [Groupoid I] in
/-- On all components the prescribed observation changes by the
original map of test algebras, including nonflat maps. -/
theorem schemePointValue_map (p : schemePts) :
    chartValue (S := U) P Q same edge side a polynomials (coordsU (pull p)) =
      fun j => b (chartValue (S := S) P Q same edge side a polynomials (coords p) j) := by
  rw [schemeCoordinate_map]
  exact chartCoefficientPoint_value P Q same edge side a polynomials b (coords p)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
