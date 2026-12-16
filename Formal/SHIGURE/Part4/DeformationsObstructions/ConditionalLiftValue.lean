import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftCriterion

/-!
# Reduction of the marked identification and evaluation in Corollary 8.9

For the conditional fiber in Theorem 12.2 the candidate and the two
identification matrices reduce together. Read the original endpoint
object and its polynomial value from this same tuple.
-/

universe u
noncomputable section
namespace SHIGURE.ConditionalLift
open ConstrainedChanges ConstrainedChanges.FinitePolynomialConditionalAffine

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

/-- Corollary 8.9 evaluates an admissible object on the coordinates of its
own diagram and specified identification. -/
theorem chartValue_coordinates
    (x : Admissible P Q same T edge side a polynomials equations units S) :
    chartValue (S := S) P Q same edge side a polynomials
        (coordinates P Q same T edge side a polynomials equations units x) =
      originalValue (S := S) P Q same T edge side a polynomials x.val := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  let e := chartEndpointObjectEquiv (S := S) P Q same T edge side a
  exact (originalValue_formula (S := S) P Q same T edge side a polynomials
    (e.symm x.val)).symm.trans (congrArg
      (originalValue (S := S) P Q same T edge side a polynomials) (e.apply_symm_apply x.val))

variable {U : Type u} [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]
  (π : S →ₐ[R] U)
  {y : Admissible P Q same T edge side a polynomials equations units U}
  (x : Strict P Q same T edge side a polynomials equations units π y)

/-- In Setting 12.1 the reduced coordinates of both identification matrices
recover the original endpoint object with its specified isomorphism. -/
theorem Strict.reduced_endpoint :
    chartEndpointObjectEquiv (S := U) P Q same T edge side a
      (chartCoefficientPoint P Q same edge side a π
        (coordinates P Q same T edge side a polynomials equations units x.val)) = y.val := by
  letI := indexedSemanticGroupoid (R := U) P Q same T
  let e := chartEndpointObjectEquiv (S := U) P Q same T edge side a
  exact (congrArg e x.property).trans (e.apply_symm_apply y.val)

/-- For any strict lift in Theorem 12.2 the entire evaluation vector reduces
to that of the given object, by polynomiality in the marked coordinates. -/
theorem Strict.reduce_originalValue :
    (fun j => π (originalValue (S := S) P Q same T edge side a polynomials x.val.val j)) =
      originalValue (S := U) P Q same T edge side a polynomials y.val := by
  have h := chartCoefficientPoint_value P Q same edge side a polynomials π
    (coordinates P Q same T edge side a polynomials equations units x.val)
  rw [x.property, chartValue_coordinates, chartValue_coordinates] at h
  exact h.symm

end SHIGURE.ConditionalLift
