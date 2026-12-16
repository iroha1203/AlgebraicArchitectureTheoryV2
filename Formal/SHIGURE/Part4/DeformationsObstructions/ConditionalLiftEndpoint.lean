import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineLociPoints
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftPoints

/-!
# Conditional chart components and the original endpoint fiber

## Implementation notes

The external theory isomorphism is discrete chart data. Taking a sigma
over that isomorphism and the translation avoids assuming either set is
finite. The comparison with the original groupoid uses its actual objects
with a specified endpoint isomorphism, before taking any quotient.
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

/-- The original objects with fixed endpoint identification and admissible value. -/
abbrev Admissible (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] :=
  letI := indexedSemanticGroupoid (R := S) P Q same T
  {x : EndpointFiber (FinitePolynomialConditional.endpoint (R := S) P Q same T edge side)
      (fixedAtTest (S := S) a) //
    originalValue (S := S) P Q same T edge side a polynomials x ∈
      PolynomialEvaluationChart.valueLocus equations units S}

/-- A point of an absolute algebra for each possible translation and theory comparison. -/
abbrev ComponentPoint (S : Type u) [CommRing S] [Algebra R S] :=
  Σ i : I, Σ τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base,
      (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
        →ₐ[R] S

/-- Select the original translation, theory comparison, candidate, and both
matrices, retaining precisely the equation and unit locus of Corollary 8.9. -/
def componentRead :
    ComponentPoint P Q same edge side a polynomials equations units S ≃
      FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units :=
  Equiv.sigmaCongrRight fun i => Equiv.sigmaCongrRight fun τ =>
    absolute (R := R) (S := S)
      (componentConditionalChart P Q same edge side a polynomials equations units i τ)

/-- The marked coordinates read off from the original reduction, including
the complete fixed identification, form exactly a finite conditional point. -/
def endpoint :
    FiniteConditionalPoint (S := S) P Q same edge side a polynomials equations units ≃
      Admissible P Q same T edge side a polynomials equations units S := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (finiteConditionalPointEquiv (S := S) P Q same edge side a polynomials equations units).trans
    ((chartEndpointObjectEquiv (S := S) P Q same T edge side a).subtypeEquiv
      (fun x => by rw [originalValue_formula]))

/-- The chart algebra is absolute over the coefficient ring of the fixed data. -/
def represented :
    ComponentPoint P Q same edge side a polynomials equations units S ≃
      Admissible P Q same T edge side a polynomials equations units S :=
  (componentRead P Q same edge side a polynomials equations units).trans
    (endpoint P Q same T edge side a polynomials equations units)

end SHIGURE.ConditionalLift
