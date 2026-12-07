import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineConsumer

/-! # The pointwise value of the original chart evaluation -/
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
  {q : ℕ}
  (polynomials : (i : I) → (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base) →
      Fin q → ComponentPolynomial (R := R) P Q same edge side a i τ)
variable (invariant :
  letI := indexedSemanticGroupoid (R := S) P Q same T
  ∀ {x y : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a)}, (x ⟶ y) →
    originalValue (S := S) P Q same T edge side a polynomials x =
      originalValue (S := S) P Q same T edge side a polynomials y)

/-- The native evaluation on the chart functor has the extracted polynomial
value at every chart object. This is the evaluation formula in Construction 8.8. -/
theorem chart_evaluation_formula
    (x : ChartGroupoid (S := S) P Q same T edge side a) :
    letI := indexedSemanticGroupoid (R := S) P Q same T
    (((chartEndpointEquivalence (S := S) P Q same T edge side a).functor ⋙
      polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant).obj x).as =
        chartValue (S := S) P Q same edge side a polynomials x := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  let C := chartEndpointEquivalence (S := S) P Q same T edge side a
  let F := polynomialOriginalEvaluation (S := S) P Q same T edge side a polynomials invariant
  let coordinate := chartEndpointObjectEquiv (S := S) P Q same T edge side a
  let value := originalValue (S := S) P Q same T edge side a polynomials
  have obj_readout : C.functor.obj x = coordinate x := rfl
  have eval_readout : ((C.functor ⋙ F).obj x).as = value (C.functor.obj x) := rfl
  have formula : value (coordinate x) = chartValue (S := S) P Q same edge side a polynomials x :=
    originalValue_formula (S := S) P Q same T edge side a polynomials x
  exact eval_readout.trans ((congrArg value obj_readout).trans formula)

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
