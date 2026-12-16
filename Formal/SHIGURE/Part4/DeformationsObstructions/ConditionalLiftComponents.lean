import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftEndpoint
import Formal.SHIGURE.Part4.DeformationsObstructions.ConditionalLiftSigma

/-!
# Lifts of a component in the total chart

Postcomposition acts on the whole point of the algebra over the fixed
data. A scheme lift cannot move to another translation or theory component.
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

variable {U : Type u} [CommRing U] [Algebra R U] (π : S →ₐ[R] U)

/-- The rule for scalar change on the full family of absolute chart points. -/
def mapComponent :
    ComponentPoint P Q same edge side a polynomials equations units S →
      ComponentPoint P Q same edge side a polynomials equations units U :=
  over fun _ => over fun _ f => π.comp f

variable (i : I)
  (τ : diagramPolynomialTheory (P i)
    (originalVertexFromShape P Q same i (selectedVertex Q edge side)) ≅ a.of.base)
  (f : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
    →ₐ[R] U)

/-- Every candidate in the total chart with the specified reduction is
the extension of a unique strict lift in the indicated absolute chart. -/
def componentFiber :
    {g : (componentConditionalChart P Q same edge side a polynomials equations units i τ).CoordinateRing
      →ₐ[R] S // π.comp g = f} ≃
    {x // mapComponent P Q same edge side a polynomials equations units π x = ⟨i, τ, f⟩} := by
  let M (j : I) (t : diagramPolynomialTheory (P j)
      (originalVertexFromShape P Q same j (selectedVertex Q edge side)) ≅ a.of.base)
      (g : (componentConditionalChart P Q same edge side a polynomials equations units j t).CoordinateRing
        →ₐ[R] S) := π.comp g
  exact (sameComponent (M i) τ f).trans
    (sameComponent (fun j => over (M j)) i ⟨τ, f⟩)

end SHIGURE.ConditionalLift
