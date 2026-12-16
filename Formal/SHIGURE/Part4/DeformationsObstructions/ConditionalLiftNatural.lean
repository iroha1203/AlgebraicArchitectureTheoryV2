import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftCriterion

/-!
# Naturality of the conditional lifts in Theorem 12.2

The coefficient map is over the common reduction ring. We compare its
action on the marked coordinates of Corollary 8.9 with postcomposition
on the algebra of the chosen component.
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
  {U : Type u} [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]
  (π : S →ₐ[R] U) (i : I)
  (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base)
  (f : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
    →ₐ[R] U)

/-- Projection of `endpointLifts` at a lift of Setting 12.1. The two discrete
labels of the reduced point specify the component used by `represented`. -/
theorem endpointLifts_val
    (h : {b : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
        →ₐ[R] S // π.comp b = f}) :
    (endpointLifts P Q same T edge side a polynomials equations units π i τ f h).val =
      represented P Q same T edge side a polynomials equations units ⟨i, τ, h.val⟩ :=
  rfl

variable {V : Type u} [CommRing V] [Algebra R V] [Algebra k V] [IsScalarTower k R V]

/-- Theorem 12.2 for the fiber of Corollary 8.9. For a map of reductions,
`endpointLifts` transports the candidate coefficients and both matrices of
the endpoint identification by the original chart action. -/
theorem endpointLifts_natural (π' : V →ₐ[R] U) (g : S →ₐ[R] V) (hg : π'.comp g = π)
    (h : {b : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
        →ₐ[R] S // π.comp b = f}) :
    coordinates P Q same T edge side a polynomials equations units
        (endpointLifts P Q same T edge side a polynomials equations units π' i τ f
          ⟨g.comp h.val, by rw [← AlgHom.comp_assoc, hg, h.property]⟩).val =
      chartCoefficientPoint P Q same edge side a g
        (coordinates P Q same T edge side a polynomials equations units
          (endpointLifts P Q same T edge side a polynomials equations units π i τ f h).val) := by
  rw [endpointLifts_val, endpointLifts_val]
  exact (coordinates_natural P Q same T edge side a polynomials equations units g ⟨i, τ, h.val⟩).symm

end SHIGURE.ConditionalLift
