import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLociGoodObject

/-! # The original finite conditional groupoid from its constructed component charts -/

universe u e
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
variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

/-- The finite component presentation carries the full original groupoid
on good objects, hence every original GL comparison and external-alpha equation. -/
abbrev FiniteConditionalGroupoid :=
  letI := indexedSemanticGroupoid (R := S) P Q same T
  InducedCategory
    (Good ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
      polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant)
      (PolynomialEvaluationChart.valueLocus equations units S)).FullSubcategory
    (finiteConditionalGoodObjectEquiv (S := S) P Q same T edge side a polynomials equations units invariant)

/-- The componentwise finite affine presentation recovers Construction 8.8
with the same single a_R, every original index/theory component, the same
polynomial evaluation, and all original comparisons. Infinite component sets
are retained as sums and are not represented as one finite affine scheme. -/
def finiteConditionalEquivalence :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    FiniteConditionalGroupoid (S := S) P Q same T edge side a polynomials equations units invariant ≌
      FinitePolynomialConditional.Solutions (R := S) P Q same T edge side
        (fixedAtTest (S := S) a)
        (polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant)
        (PolynomialEvaluationChart.valueLocus equations units S) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (inducedObjectEquivalence
    (finiteConditionalGoodObjectEquiv (S := S) P Q same T edge side a
      polynomials equations units invariant)).trans
      (polynomialConditionalEquivalence (S := S) P Q same T edge side a
        polynomials invariant (PolynomialEvaluationChart.valueLocus equations units S))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
