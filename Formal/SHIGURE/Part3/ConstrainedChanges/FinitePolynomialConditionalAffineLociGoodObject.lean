import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineGoodObjects
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLociFormula

/-! # Good original objects from every finite component -/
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

/-- The actual original evaluation formula, not an assumed formula field,
identifies the generated finite f/g tuples with good objects of the original chart. -/
def finiteConditionalGoodObjectEquiv :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units ≃
      (Good ((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
        polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant)
        (PolynomialEvaluationChart.valueLocus equations units S)).FullSubcategory := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (finiteConditionalPointEquiv (S := S) P Q same edge side a polynomials equations units).trans
    (goodValueObjectEquiv
      (fun x : ChartGroupoid (S := S) P Q same T edge side a =>
        (((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
          polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant).obj x).as)
      (chartValue (S := S) P Q same edge side a polynomials)
      (chart_evaluation_formula (S := S) P Q same T edge side a polynomials invariant)
      (PolynomialEvaluationChart.valueLocus equations units S))

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
