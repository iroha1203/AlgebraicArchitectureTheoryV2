import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineChartCoefficient
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftComponents

/-!
# Coefficient action on the fixed identification in Setting 12.1

Use the original chart coefficient operation on both matrices and on
the diagram. The inverse object equivalence reads coordinates of any
admissible endpoint object, including its specified isomorphism.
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

/-- Read all coordinates directly from the original object of the endpoint fiber. -/
def coordinates (x : Admissible P Q same T edge side a polynomials equations units S) :
    ChartPoint (S := S) P Q same edge side a := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (chartEndpointObjectEquiv (S := S) P Q same T edge side a).symm x.val

/-- Two objects having the same coordinates have the same specified identification. -/
theorem coordinates_injective :
    Function.Injective (coordinates (S := S) P Q same T edge side a polynomials equations units) := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact fun _ _ h => Subtype.ext
    ((chartEndpointObjectEquiv (S := S) P Q same T edge side a).symm.injective h)

/-- The independent inverse reads precisely the tuple of the represented chart. -/
theorem coordinates_represented
    (x : ComponentPoint P Q same edge side a polynomials equations units S) :
    coordinates P Q same T edge side a polynomials equations units
      (represented P Q same T edge side a polynomials equations units x) =
      (finiteConditionalPointEquiv (S := S) P Q same edge side a polynomials equations units
        (componentRead P Q same edge side a polynomials equations units x)).val := by
  letI := indexedSemanticGroupoid (R := S) P Q same T
  exact (chartEndpointObjectEquiv (S := S) P Q same T edge side a).symm_apply_apply _

variable {U : Type u} [CommRing U] [Algebra R U] [Algebra k U] [IsScalarTower k R U]
  (π : S →ₐ[R] U)

/-- The direct matrix action agrees with the action on the absolute algebra.
In particular the coefficient point, both matrices and the translation are retained. -/
theorem coordinates_natural
    (x : ComponentPoint P Q same edge side a polynomials equations units S) :
    chartCoefficientPoint P Q same edge side a π
        (coordinates P Q same T edge side a polynomials equations units
          (represented P Q same T edge side a polynomials equations units x)) =
      coordinates P Q same T edge side a polynomials equations units
        (represented P Q same T edge side a polynomials equations units
          (mapComponent P Q same edge side a polynomials equations units π x)) := by
  rw [coordinates_represented, coordinates_represented]
  rcases x with ⟨i, τ, f⟩
  rfl

end SHIGURE.ConditionalLift
